import Std
namespace CSAD18

def T (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2
def orbit (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => T (orbit n k)
def prod (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | x::xs => f x * prod f xs

theorem prod_append (f : Nat → Nat) (xs ys : List Nat) :
    prod f (xs++ys)=prod f xs*prod f ys := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih => simp [prod,ih,Nat.mul_assoc]

theorem prod_perm (f : Nat → Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    prod f xs=prod f ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [prod,ih]
  | swap x y xs => simp [prod,Nat.mul_assoc,Nat.mul_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem prod_pos (f : Nat → Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, 0<f x) : 0<prod f xs := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    exact Nat.mul_pos (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem prod_pow (f : Nat → Nat) (xs : List Nat) (k : Nat) :
    prod (fun x => (f x)^k) xs = (prod f xs)^k := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih => simp [prod,ih,Nat.mul_pow]

theorem prod_scale (c : Nat) (f : Nat → Nat) (xs : List Nat) :
    prod (fun x => c*f x) xs = c^xs.length * prod f xs := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih => simp [prod,ih,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem prod_cross (a b c d : Nat → Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, a x*b x≤c x*d x) :
    prod a xs*prod b xs ≤ prod c xs*prod d xs := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hmul := Nat.mul_le_mul hx ht
    simpa [prod,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hmul

theorem ratio_step (m x : Nat) (h : m+1≤x) :
    m*x ≤ (m+1)*(x-1) := by
  have hx : x = (x-1)+1 := by omega
  calc
    m*x = m*(x-1)+m := by conv => lhs; rw [hx]; simp [Nat.mul_add]
    _ ≤ m*(x-1)+(x-1) := Nat.add_le_add_left (by omega) _
    _ = (m+1)*(x-1) := by simp [Nat.add_mul]

-- Consecutive integers maximize the product of x/(x-1).
theorem sorted_harmonic (xs : List Nat) (m : Nat)
    (hs : xs.Pairwise (fun x y => x<y))
    (hb : ∀ x ∈ xs, m+1≤x) :
    m*prod id xs ≤ (m+xs.length)*prod (fun x=>x-1) xs := by
  induction xs generalizing m with
  | nil => simp [prod]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    have hx := hb x (by simp)
    have htail : ∀ y ∈ xs, m+1+1≤y := by
      intro y hy
      have hxy := hs.1 y hy
      omega
    have ht := ih (m+1) hs.2 htail
    have hstep := ratio_step m x hx
    simp only [prod,id,List.length_cons]
    calc
      m*(x*prod id xs) = (m*x)*prod id xs := by simp [Nat.mul_assoc]
      _ ≤ ((m+1)*(x-1))*prod id xs := Nat.mul_le_mul_right _ hstep
      _ = (x-1)*((m+1)*prod id xs) := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ ≤ (x-1)*((m+1+xs.length)*prod (fun x=>x-1) xs) := Nat.mul_le_mul_left _ ht
      _ = (m+(xs.length+1))*((x-1)*prod (fun x=>x-1) xs) := by
        simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem sorted_strict_of_nodup (xs : List Nat)
    (h : xs.Pairwise (fun x y => x≤y)) (hn : xs.Nodup) :
    xs.Pairwise (fun x y => x<y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at h ⊢
    rw [List.nodup_cons] at hn
    refine ⟨?_,ih h.2 hn.2⟩
    intro y hy
    have hle := h.1 y hy
    have hne : x≠y := by intro he; subst y; exact hn.1 hy
    omega

theorem distinct_harmonic (xs : List Nat) (m : Nat)
    (hn : xs.Nodup) (hb : ∀ x ∈ xs, m+1≤x) :
    m*prod id xs ≤ (m+xs.length)*prod (fun x=>x-1) xs := by
  let ys := xs.mergeSort (fun a b : Nat => decide (a≤b))
  have hp : ys.Perm xs := List.mergeSort_perm xs _
  have hsort : ys.Pairwise (fun x y => x≤y) := by
    have h := List.sorted_mergeSort
      (le := fun a b : Nat => decide (a≤b))
      (by intro a b c hab hbc; simp at hab hbc ⊢; omega)
      (by intro a b; simp; omega) xs
    simpa [ys] using h
  have hnd := hp.nodup_iff.mpr hn
  have hb' : ∀ y ∈ ys, m+1≤y := fun y hy => hb y (hp.mem_iff.mp hy)
  have h := sorted_harmonic ys m (sorted_strict_of_nodup ys hsort hnd) hb'
  rw [prod_perm id hp, prod_perm (fun x=>x-1) hp, hp.length_eq] at h
  exact h

-- Algebraic cube correction, written without division.
theorem local_cube_offset (y : Nat) :
    (3*(y+1)+1)^3*y ≤ (3*(y+1))^3*(y+1) := by
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_one,Nat.one_mul,Nat.reduceMul]
  simp only [
    show y*(y*(y*27)) = 27*(y*(y*y)) by ac_rfl,
    show y*(y*(y*9)) = 9*(y*(y*y)) by ac_rfl,
    show y*(y*27) = 27*(y*y) by ac_rfl,
    show y*(y*9) = 9*(y*y) by ac_rfl,
    show y*(y*3) = 3*(y*y) by ac_rfl]
  simp only [show y*(27*(y*y)) = 27*(y*(y*y)) by ac_rfl,
    show y*(9*(y*y)) = 9*(y*(y*y)) by ac_rfl]
  omega

theorem local_cube (x : Nat) (hx : 1≤x) :
    (3*x+1)^3*(x-1) ≤ (3*x)^3*x := by
  obtain ⟨y,hy⟩ : ∃ y, x=y+1 := ⟨x-1,by omega⟩
  subst x
  simpa using local_cube_offset y

theorem distinct_cube_correction (xs : List Nat) (m : Nat) (hm : 0<m)
    (hs : xs.Nodup) (hb : ∀ x ∈ xs, m+1≤x) :
    m*(prod (fun x=>3*x+1) xs)^3 ≤
      (m+xs.length)*(3^xs.length*prod id xs)^3 := by
  have hcross := prod_cross (fun x => (3*x+1)^3) (fun x=>x-1)
      (fun x => (3*x)^3) id xs (fun x hx => local_cube x (by have := hb x hx; omega))
  rw [prod_pow, prod_pow] at hcross
  have hscale := prod_scale 3 id xs
  have hscale' : prod (fun x=>3*x) xs=3^xs.length*prod id xs := hscale
  rw [hscale'] at hcross
  have hh := distinct_harmonic xs m hs hb
  have hp := prod_pos (fun x=>x-1) xs (fun x hx=>by have := hb x hx; change 0<x-1; omega)
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    (m*(prod (fun x=>3*x+1) xs)^3)*prod (fun x=>x-1) xs
      = m*((prod (fun x=>3*x+1) xs)^3*prod (fun x=>x-1) xs) := by simp [Nat.mul_assoc]
    _ ≤ m*((3^xs.length*prod id xs)^3*prod id xs) := Nat.mul_le_mul_left _ hcross
    _ = (3^xs.length*prod id xs)^3*(m*prod id xs) := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ ≤ (3^xs.length*prod id xs)^3*((m+xs.length)*prod (fun x=>x-1) xs) := Nat.mul_le_mul_left _ hh
    _ = ((m+xs.length)*(3^xs.length*prod id xs)^3)*prod (fun x=>x-1) xs := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

def trace (n k : Nat) := (List.range k).map (orbit n)
def odds (n k : Nat) := (trace n k).filter (fun x=> x%2 != 0)
def oddCount (n k : Nat) := (odds n k).length

theorem odds_succ (n k : Nat) :
    odds n (k+1)=odds n k ++ (if orbit n k%2=0 then [] else [orbit n k]) := by
  unfold odds trace
  rw [List.range_succ,List.map_append,List.filter_append]
  by_cases h : orbit n k%2=0
  · simp [h]
  · have h1 : orbit n k%2=1 := by omega
    simp [h1]

theorem twice_step (n : Nat) : 2*T n = if n%2=0 then n else 3*n+1 := by
  unfold T
  split <;> omega

theorem orbit_product (n k : Nat) :
    2^k*orbit n k*prod id (odds n k) = n*prod (fun x=>3*x+1) (odds n k) := by
  induction k with
  | zero => simp [orbit,odds,trace,prod]
  | succ k ih =>
    rw [odds_succ,prod_append,prod_append]
    have ht := twice_step (orbit n k)
    by_cases h : orbit n k%2=0
    · simp only [h,if_true,prod,Nat.mul_one]
      rw [Nat.pow_succ,orbit]
      rw [show 2^k*2*T (orbit n k)=2^k*(2*T (orbit n k)) by simp [Nat.mul_assoc],ht,if_pos h]
      exact ih
    · simp only [h,if_false,prod,id,Nat.mul_one]
      rw [Nat.pow_succ,orbit]
      rw [show 2^k*2*T (orbit n k)=2^k*(2*T (orbit n k)) by simp [Nat.mul_assoc],ht,if_neg h]
      calc
        2^k*(3*orbit n k+1)*(prod id (odds n k)*orbit n k)
          = (2^k*orbit n k*prod id (odds n k))*(3*orbit n k+1) := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        _ = n*(prod (fun x=>3*x+1) (odds n k)*(3*orbit n k+1)) := by rw [ih,Nat.mul_assoc]

theorem odd_list_bound (n k : Nat)
    (hs : ∀ j, j<k → n≤orbit n j) :
    ∀ x ∈ odds n k, n≤x := by
  intro x hx
  unfold odds trace at hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
  exact hs j (List.mem_range.mp hj)

theorem odd_list_nodup (n k : Nat)
    (hi : ∀ i j, i<j → j<k → orbit n i≠orbit n j) :
    (odds n k).Nodup := by
  have h : (trace n k).Nodup := by
    unfold trace List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi' hj' hij
    rw [List.getElem_range,List.getElem_range]
    exact hi i j hij (by simpa using hj')
  exact List.Pairwise.filter _ h

theorem odd_count_le (n k : Nat) : oddCount n k≤k := by
  unfold oddCount odds trace
  have h := List.length_filter_le (fun x : Nat => x%2 !=0) ((List.range k).map (orbit n))
  simpa using h

-- Main bound, no unproved parity-distribution condition.
theorem prefix_cube_bound (n k : Nat) (hn : 2≤n)
    (hs : ∀ j, j<k → n≤orbit n j)
    (hi : ∀ i j, i<j → j<k → orbit n i≠orbit n j) :
    (n-1)*(2^k*orbit n k)^3 ≤
      (n-1+oddCount n k)*(n*3^oddCount n k)^3 := by
  have hmin := odd_list_bound n k hs
  have hnodup := odd_list_nodup n k hi
  have hc := distinct_cube_correction (odds n k) (n-1) (by omega) hnodup
    (fun x hx=>by have := hmin x hx; omega)
  have he := orbit_product n k
  have hp := prod_pos id (odds n k) (fun x hx=>by have := hmin x hx; exact Nat.zero_lt_of_lt (show 0<n by omega) |> fun h=>Nat.lt_of_lt_of_le h this)
  unfold oddCount
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=3) hp)
  calc
    ((n-1)*(2^k*orbit n k)^3)*(prod id (odds n k))^3 =
      (n-1)*(2^k*orbit n k*prod id (odds n k))^3 := by simp [Nat.mul_pow,Nat.mul_assoc]
    _ = (n-1)*(n*prod (fun x=>3*x+1) (odds n k))^3 := by rw [he]
    _ = n^3*((n-1)*(prod (fun x=>3*x+1) (odds n k))^3) := by simp [Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ ≤ n^3*((n-1+(odds n k).length)*(3^(odds n k).length*prod id (odds n k))^3) := Nat.mul_le_mul_left _ hc
    _ = ((n-1+(odds n k).length)*(n*3^(odds n k).length)^3)*(prod id (odds n k))^3 := by simp [Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

-- R2: a strict upper certificate rules out escape.
theorem cube_escape_exclusion (m A x n D o B : Nat)
    (h : m*(A*x)^3 ≤ (m+o)*(n*D)^3)
    (hcert : (m+o)*(n*D)^3 < m*(A*(n+B))^3) :
    x<n+B := by
  by_cases hx : x<n+B
  · exact hx
  · exfalso
    have hx' : n+B≤x := by omega
    have hp := Nat.pow_le_pow_left (Nat.mul_le_mul_left A hx') 3
    have hl := Nat.mul_le_mul_left m hp
    exact Nat.not_lt_of_ge (Nat.le_trans hl h) hcert

-- A multiplicative drift bound D ≤ A*H implies a cubic escape bound.
theorem escape_from_drift (n o A D H x N B : Nat)
    (hn : 2≤n) (hnN : n≤N) (hNB : N≤B) (ho : o≤B)
    (hA : 0<A) (hd : D≤A*H)
    (hc : (n-1)*(A*x)^3 ≤ (n-1+o)*(n*D)^3)
    (hwidth : 4*N^2*H^3 < B^2) :
    x<B := by
  have hd3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left n hd) 3
  have h1 := Nat.le_trans hc (Nat.mul_le_mul_left (n-1+o) hd3)
  have h2 : (n-1)*x^3 ≤ (n-1+o)*(n*H)^3 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=3) hA)
    simpa [Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h1
  have hn2 : n≤2*(n-1) := by omega
  have hm : n-1+o≤2*B := by omega
  have hn_sq : n^2≤N^2 := Nat.pow_le_pow_left hnN 2
  have h3 : (n-1)*x^3≤(n-1)*(4*N^2*B*H^3) := by
    calc
      (n-1)*x^3 ≤ (n-1+o)*(n*H)^3 := h2
      _ = (n-1+o)*n*n^2*H^3 := by simp [Nat.mul_pow,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ ≤ (2*B)*(2*(n-1))*N^2*H^3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hm hn2) hn_sq)
      _ = (n-1)*(4*N^2*B*H^3) := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have h4 := Nat.le_of_mul_le_mul_left h3 (show 0<n-1 by omega)
  have hB : 0<B := by omega
  have h5 := Nat.mul_lt_mul_of_pos_right hwidth hB
  have h6 : 4*N^2*B*H^3 < B^3 := by
    simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h5
  by_cases hx : x<B
  · exact hx
  · have h7 := Nat.pow_le_pow_left (show B≤x by omega) 3
    exact False.elim (Nat.not_lt_of_ge h7 (Nat.lt_of_le_of_lt h4 h6))

-- R3: cycle balance forces the strict opposite of multiplicative growth.
theorem prod_odd_strict (xs : List Nat)
    (hn : xs ≠ []) (hp : ∀ x ∈ xs, 0<x) :
    3^xs.length*prod id xs < prod (fun x=>3*x+1) xs := by
  have hle : ∀ ys : List Nat, prod (fun x=>3*x) ys ≤ prod (fun x=>3*x+1) ys := by
    intro ys
    induction ys with
    | nil => simp [prod]
    | cons y ys ih => exact Nat.mul_le_mul (show 3*y≤3*y+1 by omega) ih
  rw [← prod_scale 3 id xs]
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have hpos := prod_pos (fun x=>3*x) xs (fun y hy=>by have := hp y (by simp [hy]); change 0<3*y; omega)
    simp only [prod,id]
    calc
      3*x*prod (fun x=>3*x) xs < (3*x+1)*prod (fun x=>3*x) xs :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ ≤ (3*x+1)*prod (fun x=>3*x+1) xs := Nat.mul_le_mul_left _ (hle xs)

theorem cycle_gap (n k : Nat) (hn : 2≤n) (hk : 0<k)
    (hs : ∀ j, j<k → n≤orbit n j) (hr : orbit n k=n) :
    3^oddCount n k < 2^k := by
  have hp := prod_pos id (odds n k) (fun x hx=>by
    have := odd_list_bound n k hs x hx; change 0<x; omega)
  have he := orbit_product n k
  rw [hr] at he
  have hnonempty : odds n k≠[] := by
    intro hempty
    rw [hempty] at he
    simp [prod] at he
    have hone : 1<2^k := by
      have hm := Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤k by omega)
      simp at hm
      omega
    have ht := Nat.mul_lt_mul_of_pos_right hone (show 0<n by omega)
    simp at ht
    omega
  have h := prod_odd_strict (odds n k) hnonempty (fun x hx=>by
    have := odd_list_bound n k hs x hx; omega)
  have hmul := Nat.mul_lt_mul_of_pos_left h (show 0<n by omega)
  rw [← he] at hmul
  unfold oddCount
  apply Nat.lt_of_mul_lt_mul_right
  apply Nat.lt_of_mul_lt_mul_left
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hmul

theorem cycle_cube_balance (n k : Nat) (hn : 2≤n)
    (hs : ∀ j, j<k → n≤orbit n j)
    (hi : ∀ i j, i<j → j<k → orbit n i≠orbit n j)
    (hr : orbit n k=n) :
    (n-1)*(2^k)^3 ≤ (n-1+oddCount n k)*(3^oddCount n k)^3 := by
  have h := prefix_cube_bound n k hn hs hi
  rw [hr] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=3) (show 0<n by omega))
  simpa [Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem cycle_minimum_cap_core (m A D o : Nat) (_hgap : D<A)
    (hb : m*A ≤ (m+o)*D) : m*(A-D) ≤ o*D := by
  rw [Nat.add_mul] at hb
  rw [Nat.mul_sub_left_distrib]
  omega

theorem cycle_minimum_cap (n k : Nat) (hn : 2≤n) (hk : 0<k)
    (hs : ∀ j, j<k → n≤orbit n j)
    (hi : ∀ i j, i<j → j<k → orbit n i≠orbit n j)
    (hr : orbit n k=n) :
    (n-1)*((2^k)^3-(3^oddCount n k)^3) ≤
        oddCount n k*(3^oddCount n k)^3 := by
  have hg := cycle_gap n k hn hk hs hr
  have hg3 := Nat.pow_lt_pow_left hg (by decide : 3≠0)
  exact cycle_minimum_cap_core _ _ _ _ hg3 (cycle_cube_balance n k hn hs hi hr)

#print axioms prod_append
#print axioms prod_perm
#print axioms prod_pos
#print axioms prod_pow
#print axioms prod_scale
#print axioms prod_cross
#print axioms ratio_step
#print axioms sorted_harmonic
#print axioms sorted_strict_of_nodup
#print axioms distinct_harmonic
#print axioms local_cube_offset
#print axioms local_cube
#print axioms distinct_cube_correction
#print axioms odds_succ
#print axioms twice_step
#print axioms orbit_product
#print axioms odd_list_bound
#print axioms odd_list_nodup
#print axioms odd_count_le
#print axioms prefix_cube_bound
#print axioms cube_escape_exclusion
#print axioms escape_from_drift
#print axioms prod_odd_strict
#print axioms cycle_gap
#print axioms cycle_cube_balance
#print axioms cycle_minimum_cap_core
#print axioms cycle_minimum_cap
end CSAD18
