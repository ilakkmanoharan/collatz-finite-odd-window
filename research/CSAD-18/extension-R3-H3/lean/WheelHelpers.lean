import Std

namespace CSAD18Wheel

def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3*n+1)/2

-- Candidate helper: odd input produces a nonmultiple of three.
theorem odd_step_not_three (n : Nat) (h : n % 2 = 1) :
    T n % 3 ≠ 0 := by
  unfold T
  split <;> omega

-- Candidate helper: once outside multiples of three, remain outside.
theorem step_preserves_not_three (n : Nat) (h : n % 3 ≠ 0) :
    T n % 3 ≠ 0 := by
  unfold T
  split <;> omega

-- Candidate helper for the exact cycle minimum wheel.
theorem minimum_residue (n : Nat) (h : 1 < n)
    (h3 : n % 3 ≠ 0) (h1 : n ≤ T n) (h2 : n ≤ T (T n)) :
    n % 12 = 7 ∨ n % 12 = 11 := by
  have ho : n % 2 ≠ 0 := by
    intro he
    simp [T,he] at h1
    omega
  have h4 : n % 4 ≠ 1 := by
    intro hfour
    have hs : T n = (3*n+1)/2 := by simp [T,ho]
    have hEven : T n % 2 = 0 := by rw [hs]; omega
    have htwice : T (T n) = T n / 2 := by
      show (if T n % 2 = 0 then T n / 2 else (3 * T n + 1) / 2) = T n / 2
      exact if_pos hEven
    rw [htwice,hs] at h2
    omega
  omega

-- Monotonicity of the correction factor, cross-multiplied.
theorem correction_ratio_antitone (x y : Nat) (h : y ≤ x) :
    (3*x+1)*y ≤ (3*y+1)*x := by
  calc
    (3*x+1)*y = 3*x*y+y := by simp [Nat.add_mul]
    _ ≤ 3*x*y+x := Nat.add_le_add_left h _
    _ = (3*y+1)*x := by
      simp only [Nat.add_mul, Nat.one_mul]
      ac_rfl

-- Independently checkable finite arithmetic helper; no cycle conclusion here.
theorem lower_wheel_formula (n i : Nat) (hn : n % 6 = 1 ∨ n % 6 = 5) :
    n + 6*(i/2) + (if i%2=0 then 0 else if n%6=1 then 4 else 2) ≥ n-1+3*i := by
  rcases hn with h | h <;> by_cases he : i%2=0 <;> simp [h,he] <;> omega

-- Periodic orbit interface: iterates of the actual shortcut map.
def orbit (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => T (orbit n k)

theorem orbit_preserves_not_three (n k : Nat) (h : n % 3 ≠ 0) :
    orbit n k % 3 ≠ 0 := by
  induction k with
  | zero => exact h
  | succ k ih => exact step_preserves_not_three _ ih

theorem odd_orbit_successors_not_three (n k : Nat) (h : n % 2 = 1) :
    orbit n (k+1) % 3 ≠ 0 := by
  induction k with
  | zero => exact odd_step_not_three n h
  | succ k ih => exact step_preserves_not_three _ ih

-- The residue premise is derived from a positive period and minimality,
-- rather than assumed for the cycle minimum.
theorem periodic_minimum_residue (n k : Nat) (hn : 1 < n)
    (hk : 0 < k) (hcycle : orbit n k = n)
    (hmin : ∀ j, n ≤ orbit n j) :
    n % 12 = 7 ∨ n % 12 = 11 := by
  have h1 : n ≤ T n := hmin 1
  have h2 : n ≤ T (T n) := hmin 2
  have hodd : n % 2 = 1 := by
    by_cases hz : n % 2 = 0
    · simp [T,hz] at h1
      omega
    · omega
  have h3 : n % 3 ≠ 0 := by
    cases k with
    | zero => omega
    | succ j =>
      rw [← hcycle]
      exact odd_orbit_successors_not_three n j hodd
  exact minimum_residue n hn h3 h1 h2

-- Two strictly ordered consecutive admissible values are at least two apart.
theorem wheel_gap (x y : Nat) (hxy : x < y)
    (hx : x % 6 = 1 ∨ x % 6 = 5)
    (hy : y % 6 = 1 ∨ y % 6 = 5) : x + 2 ≤ y := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega

-- Any three increasing admissible values span at least six.
theorem wheel_two_gaps (x y z : Nat) (hxy : x < y) (hyz : y < z)
    (hx : x % 6 = 1 ∨ x % 6 = 5)
    (hy : y % 6 = 1 ∨ y % 6 = 5)
    (hz : z % 6 = 1 ∨ z % 6 = 5) : x + 6 ≤ z := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    rcases hz with hz | hz <;> omega

-- A finite increasing list of admissible odd states, represented by a
-- total function with hypotheses restricted to the finite index range.
theorem sorted_wheel_lower (f : Nat → Nat) (n o i : Nat)
    (hn : 1 ≤ n) (hstart : n ≤ f 0)
    (hres : ∀ j, j < o → f j % 6 = 1 ∨ f j % 6 = 5)
    (hinc : ∀ j, j+1 < o → f j < f (j+1))
    (hi : i < o) : n-1+3*i ≤ f i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h0 : i = 0
    · subst i
      omega
    by_cases h1 : i = 1
    · subst i
      have hgap := wheel_gap (f 0) (f 1) (hinc 0 hi)
        (hres 0 (by omega)) (hres 1 hi)
      omega
    have hleft : i-2 < o := by omega
    have hmid : i-1 < o := by omega
    have ha : i-2+1 = i-1 := by omega
    have hb : i-1+1 = i := by omega
    have hA := hinc (i-2) (by omega)
    have hB := hinc (i-1) (by omega)
    rw [ha] at hA
    rw [hb] at hB
    have hg := wheel_two_gaps (f (i-2)) (f (i-1)) (f i)
      hA hB (hres _ hleft) (hres _ hmid) (hres _ hi)
    have hprev := ih (i-2) (by omega) hleft
    omega

-- Exact denominator-cleared Bernoulli-type bound, no real analysis.
theorem reverse_bernoulli_nat (a k : Nat) (hk : k ≤ a) :
    (a+1)^k * (a-k) ≤ a^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let d := a-(k+1)
    have hd : d ≤ a := by dsimp [d]; omega
    have hsub : a-k = d+1 := by dsimp [d]; omega
    have hstep : (a+1) * (a-(k+1)) ≤ a * (a-k) := by
      change (a+1)*d ≤ a*(a-k)
      rw [hsub, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left hd _
    calc
      (a+1)^(k+1) * (a-(k+1)) =
          (a+1)^k * ((a+1)*(a-(k+1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (a+1)^k * (a*(a-k)) := Nat.mul_le_mul_left _ hstep
      _ = a * ((a+1)^k*(a-k)) := by ac_rfl
      _ ≤ a * a^(k+1) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = a^(k+2) := by rw [Nat.pow_succ a (k+1)]; ac_rfl

-- This is the exact integer inequality used in the manuscript, not
-- merely a finite numerical check or a scalar approximation.
theorem local_ninth_power_bound (q : Nat) (hq : 3 < q) :
    (3*q+1)^9 * (q-3) ≤ (3*q)^9 * q := by
  have h := reverse_bernoulli_nat (3*q) 9 (by omega)
  have hsub : 3*q-9 = 3*(q-3) := by omega
  rw [hsub] at h
  have hpow : (3*q)^10 = (3*q)^9*(3*q) := by rw [Nat.pow_succ]
  rw [hpow] at h
  have h3 : 3*((3*q+1)^9*(q-3)) ≤ 3*((3*q)^9*q) := by
    calc
      3*((3*q+1)^9*(q-3)) = (3*q+1)^9*(3*(q-3)) := by ac_rfl
      _ ≤ (3*q)^9*(3*q) := h
      _ = 3*((3*q)^9*q) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h3 (by decide)

-- Transfer the ninth-power inequality from q to any larger sorted state.
theorem ninth_power_antitone_bound (x q : Nat) (hq : 3 < q) (h : q ≤ x) :
    (3*x+1)^9 * (q-3) ≤ (3*x)^9 * q := by
  have hpow := Nat.pow_le_pow_left (correction_ratio_antitone x q h) 9
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have hl := local_ninth_power_bound q hq
  have hb : ((3*x+1)^9*(q-3))*q^9 ≤ ((3*x)^9*q)*q^9 := by
    calc
      ((3*x+1)^9*(q-3))*q^9 = ((3*x+1)^9*q^9)*(q-3) := by ac_rfl
      _ ≤ ((3*q+1)^9*x^9)*(q-3) := Nat.mul_le_mul_right _ hpow
      _ = ((3*q+1)^9*(q-3))*x^9 := by ac_rfl
      _ ≤ ((3*q)^9*q)*x^9 := Nat.mul_le_mul_right _ hl
      _ = ((3*x)^9*q)*q^9 := by
        rw [Nat.mul_pow, Nat.mul_pow]
        ac_rfl
  exact Nat.le_of_mul_le_mul_right hb (Nat.pow_pos (by omega))

def wheelNum (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | i+1 => wheelNum f i * (3*f i+1)^9

def wheelDen (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | i+1 => wheelDen f i * (3*f i)^9

-- Exact denominator-cleared product telescope over the sorted lower bound.
theorem wheel_product_telescope (f : Nat → Nat) (n o : Nat)
    (hn : 7 ≤ n) (hlo : ∀ i, i < o → n-1+3*i ≤ f i) :
    wheelNum f o * (n-4) ≤ wheelDen f o * (n-4+3*o) := by
  induction o with
  | zero => simp [wheelNum, wheelDen]
  | succ i ih =>
    let q := n-1+3*i
    have hq : 3 < q := by dsimp [q]; omega
    have hlocal := ninth_power_antitone_bound (f i) q hq (hlo i (by omega))
    have hq1 : q-3 = n-4+3*i := by dsimp [q]; omega
    have hq2 : q = n-4+3*(i+1) := by dsimp [q]; omega
    rw [hq1, hq2] at hlocal
    have hp := ih (fun j hj => hlo j (by omega))
    calc
      wheelNum f (i+1)*(n-4) =
          (wheelNum f i*(n-4))*(3*f i+1)^9 := by
        simp only [wheelNum]
        ac_rfl
      _ ≤ (wheelDen f i*(n-4+3*i))*(3*f i+1)^9 :=
        Nat.mul_le_mul_right _ hp
      _ = wheelDen f i*((3*f i+1)^9*(n-4+3*i)) := by ac_rfl
      _ ≤ wheelDen f i*((3*f i)^9*(n-4+3*(i+1))) :=
        Nat.mul_le_mul_left _ hlocal
      _ = wheelDen f (i+1)*(n-4+3*(i+1)) := by
        simp only [wheelDen, Nat.mul_assoc]

theorem wheel_den_pos (f : Nat → Nat) (o : Nat)
    (hp : ∀ i, i < o → 0 < f i) : 0 < wheelDen f o := by
  induction o with
  | zero => simp [wheelDen]
  | succ i ih =>
    change 0 < wheelDen f i * (3*f i)^9
    exact Nat.mul_pos (ih (fun j hj => hp j (by omega)))
      (Nat.pow_pos (by have := hp i (by omega); omega))

-- The analytic cap follows from positive denominator and the exact
-- cycle product identity, which is explicitly left as a premise here.
theorem ninth_power_cap_from_product (f : Nat → Nat) (n o A B : Nat)
    (hn : 7 ≤ n) (hstart : n ≤ f 0)
    (hres : ∀ j, j < o → f j % 6 = 1 ∨ f j % 6 = 5)
    (hinc : ∀ j, j+1 < o → f j < f (j+1))
    (hBA : B ≤ A)
    (hprod : wheelNum f o * B = wheelDen f o * A) :
    (n-4)*(A-B) ≤ 3*o*B := by
  have hlo : ∀ i, i < o → n-1+3*i ≤ f i :=
    fun i hi => sorted_wheel_lower f n o i (by omega) hstart hres hinc hi
  have hd := wheel_den_pos f o (fun i hi => by have := hlo i hi; omega)
  have ht := wheel_product_telescope f n o hn hlo
  have hcross : wheelDen f o*(A*(n-4)) ≤
      wheelDen f o*(B*(n-4+3*o)) := by
    calc
      wheelDen f o*(A*(n-4)) = (wheelDen f o*A)*(n-4) := by ac_rfl
      _ = (wheelNum f o*B)*(n-4) := by rw [hprod]
      _ = (wheelNum f o*(n-4))*B := by ac_rfl
      _ ≤ (wheelDen f o*(n-4+3*o))*B := Nat.mul_le_mul_right _ ht
      _ = wheelDen f o*(B*(n-4+3*o)) := by ac_rfl
  have hc := Nat.le_of_mul_le_mul_left hcross hd
  have hdif : B+(A-B) = A := Nat.add_sub_of_le hBA
  have hleft : A*(n-4) = B*(n-4)+(A-B)*(n-4) := by
    calc
      A*(n-4) = (B+(A-B))*(n-4) := by rw [hdif]
      _ = B*(n-4)+(A-B)*(n-4) := Nat.add_mul B (A-B) (n-4) 
  have hright : B*(n-4+3*o) = B*(n-4)+3*o*B := by
    rw [Nat.mul_add]
    ac_rfl
  rw [hleft, hright] at hc
  have hf := Nat.le_of_add_le_add_left hc
  simpa only [Nat.mul_comm (n-4) (A-B)] using hf

#print axioms wheel_den_pos
#print axioms ninth_power_cap_from_product

#print axioms ninth_power_antitone_bound
#print axioms wheel_product_telescope

#print axioms reverse_bernoulli_nat
#print axioms local_ninth_power_bound

#print axioms wheel_gap
#print axioms wheel_two_gaps
#print axioms sorted_wheel_lower

#print axioms orbit_preserves_not_three
#print axioms odd_orbit_successors_not_three
#print axioms periodic_minimum_residue
#print axioms odd_step_not_three
#print axioms step_preserves_not_three
#print axioms minimum_residue
#print axioms correction_ratio_antitone
#print axioms lower_wheel_formula
end CSAD18Wheel
