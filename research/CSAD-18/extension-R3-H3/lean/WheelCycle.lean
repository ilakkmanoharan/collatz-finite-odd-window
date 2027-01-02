import DistinctCorrection
import WheelHelpers

namespace CSAD18Wheel

theorem orbit_matches (n i : Nat) : CSAD18.orbit n i = orbit n i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [CSAD18.orbit, orbit, ih]
    rfl

theorem num_as_prod (f : Nat → Nat) (o : Nat) :
    wheelNum f o = CSAD18.prod (fun x => (3*x+1)^9) ((List.range o).map f) := by
  induction o with
  | zero => rfl
  | succ i ih =>
    rw [wheelNum, List.range_succ, List.map_append, CSAD18.prod_append, ih]
    simp [CSAD18.prod]

theorem den_as_prod (f : Nat → Nat) (o : Nat) :
    wheelDen f o = CSAD18.prod (fun x => (3*x)^9) ((List.range o).map f) := by
  induction o with
  | zero => rfl
  | succ i ih =>
    rw [wheelDen, List.range_succ, List.map_append, CSAD18.prod_append, ih]
    simp [CSAD18.prod]

theorem getD_eq (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

theorem map_range_getD (xs : List Nat) :
    (List.range xs.length).map (fun i => xs.getD i 0) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    exact getD_eq xs i h2

-- Actual shortcut periodic orbit, not an assumed product identity.
-- hmin describes a global minimum of the periodic orbit; hi gives simplicity
-- over its given period. All product and odd-state facts are derived.
theorem periodic_cycle_ninth_cap (n k : Nat) (hn : 2 ≤ n) (hk : 0 < k)
    (hr : CSAD18.orbit n k = n) (hmin : ∀ j, n ≤ CSAD18.orbit n j)
    (hi : ∀ i j, i < j → j < k → CSAD18.orbit n i ≠ CSAD18.orbit n j) :
    (n % 12 = 7 ∨ n % 12 = 11) ∧
    (n-4)*((2^k)^9-(3^CSAD18.oddCount n k)^9) ≤
        3*CSAD18.oddCount n k*(3^CSAD18.oddCount n k)^9 := by
  have hperiod : orbit n k = n := by rw [← orbit_matches]; exact hr
  have hmin' : ∀ j, n ≤ orbit n j := fun j => by rw [← orbit_matches]; exact hmin j
  have hresn := periodic_minimum_residue n k (by omega) hk hperiod hmin'
  have hn7 : 7 ≤ n := by omega
  have hn3 : n % 3 ≠ 0 := by omega
  have hodd : n % 2 ≠ 0 := by omega
  let xs := CSAD18.odds n k
  let ys := xs.mergeSort (fun a b : Nat => decide (a≤b))
  let f := fun i : Nat => ys.getD i 0
  have hperm : ys.Perm xs := List.mergeSort_perm xs _
  have hsorted : ys.Pairwise (fun x y => x≤y) := by
    have h := List.sorted_mergeSort
      (le := fun a b : Nat => decide (a≤b))
      (by intro a b c hab hbc; simp at hab hbc ⊢; omega)
      (by intro a b; simp; omega) xs
    simpa [ys] using h
  have hnodup : ys.Nodup := hperm.nodup_iff.mpr (CSAD18.odd_list_nodup n k hi)
  have hstrict := CSAD18.sorted_strict_of_nodup ys hsorted hnodup
  have hxs : ∀ x ∈ xs, n ≤ x := CSAD18.odd_list_bound n k (fun j _ => hmin j)
  have hmem : n ∈ xs := by
    unfold xs CSAD18.odds CSAD18.trace
    apply List.mem_filter.mpr
    constructor
    · exact List.mem_map.mpr ⟨0, List.mem_range.mpr hk, rfl⟩
    · simp; omega
  have hys_pos : 0 < ys.length := by
    apply List.length_pos_iff.mpr
    intro he
    have hm := hperm.mem_iff.mpr hmem
    rw [he] at hm
    simp at hm
  have hstart : n ≤ f 0 := by
    change n ≤ ys.getD 0 0
    rw [getD_eq ys 0 hys_pos]
    exact hxs _ (hperm.mem_iff.mp (List.getElem_mem hys_pos))
  have hres : ∀ j, j < ys.length → f j % 6 = 1 ∨ f j % 6 = 5 := by
    intro j hj
    have hm : f j ∈ xs := by
      apply hperm.mem_iff.mp
      change ys.getD j 0 ∈ ys
      rw [getD_eq ys j hj]
      exact List.getElem_mem hj
    unfold xs CSAD18.odds CSAD18.trace at hm
    obtain ⟨hmap,ho⟩ := List.mem_filter.mp hm
    obtain ⟨t,ht,hteq⟩ := List.mem_map.mp hmap
    have h3 : f j % 3 ≠ 0 := by
      rw [← hteq, orbit_matches]
      exact orbit_preserves_not_three n t hn3
    have h2 : f j % 2 ≠ 0 := by simp at ho; omega
    omega
  have hinc : ∀ j, j+1 < ys.length → f j < f (j+1) := by
    intro j hj
    change ys.getD j 0 < ys.getD (j+1) 0
    rw [getD_eq ys j (by omega), getD_eq ys (j+1) hj]
    exact List.pairwise_iff_getElem.mp hstrict j (j+1) (by omega) hj (by omega)
  have hN := num_as_prod f ys.length
  have hD := den_as_prod f ys.length
  have hmap : (List.range ys.length).map f = ys := map_range_getD ys
  rw [hmap, CSAD18.prod_pow, CSAD18.prod_perm (fun x => 3*x+1) hperm] at hN
  rw [hmap, CSAD18.prod_pow, CSAD18.prod_perm (fun x => 3*x) hperm] at hD
  have hscale : CSAD18.prod (fun x => 3*x) xs =
      3^xs.length*CSAD18.prod id xs := CSAD18.prod_scale 3 id xs
  rw [hscale] at hD
  have he := CSAD18.orbit_product n k
  rw [hr] at he
  have hbalance : 2^k * CSAD18.prod id xs =
      CSAD18.prod (fun x => 3*x+1) xs := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<n by omega)
    simpa [xs, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using he
  have hprod : wheelNum f ys.length * (3^xs.length)^9 =
      wheelDen f ys.length * (2^k)^9 := by
    rw [hN,hD,←hbalance]
    simp [Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hgap := CSAD18.cycle_gap n k hn hk (fun j _ => hmin j) hr
  have hgap' : (3^xs.length)^9 ≤ (2^k)^9 :=
    Nat.pow_le_pow_left (Nat.le_of_lt hgap) 9
  have hcap := ninth_power_cap_from_product f n ys.length ((2^k)^9) ((3^xs.length)^9)
    hn7 hstart hres hinc hgap' hprod
  rw [hperm.length_eq] at hcap
  exact ⟨hresn,hcap⟩

theorem orbit_add (n k i : Nat) :
    CSAD18.orbit n (k+i) = CSAD18.orbit (CSAD18.orbit n k) i := by
  induction i with
  | zero => simp [CSAD18.orbit]
  | succ i ih =>
    change CSAD18.T (CSAD18.orbit n (k+i)) =
      CSAD18.T (CSAD18.orbit (CSAD18.orbit n k) i)
    rw [ih]

theorem periodic_min_from_finite (n k : Nat) (hk : 0 < k)
    (hr : CSAD18.orbit n k = n)
    (hs : ∀ j, j < k → n ≤ CSAD18.orbit n j) :
    ∀ j, n ≤ CSAD18.orbit n j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hj : j < k
    · exact hs j hj
    · have hsplit : j = k+(j-k) := by omega
      calc
        n ≤ CSAD18.orbit n (j-k) := ih (j-k) (by omega)
        _ = CSAD18.orbit n j := by
          conv => rhs; rw [hsplit, orbit_add, hr]

-- Exact simple positive shortcut-cycle reduction with only finite-period
-- minimum assumptions, matching the paper's R1 claim.
theorem simple_cycle_ninth_cap (n k : Nat) (hn : 2 ≤ n) (hk : 0 < k)
    (hr : CSAD18.orbit n k = n)
    (hs : ∀ j, j < k → n ≤ CSAD18.orbit n j)
    (hi : ∀ i j, i < j → j < k → CSAD18.orbit n i ≠ CSAD18.orbit n j) :
    (n % 12 = 7 ∨ n % 12 = 11) ∧
    3^CSAD18.oddCount n k < 2^k ∧
    (n-4)*((2^k)^9-(3^CSAD18.oddCount n k)^9) ≤
        3*CSAD18.oddCount n k*(3^CSAD18.oddCount n k)^9 := by
  have hc := periodic_cycle_ninth_cap n k hn hk hr
    (periodic_min_from_finite n k hk hr hs) hi
  exact ⟨hc.1, CSAD18.cycle_gap n k hn hk hs hr, hc.2⟩

#print axioms orbit_add
#print axioms periodic_min_from_finite
#print axioms simple_cycle_ninth_cap

#print axioms orbit_matches
#print axioms num_as_prod
#print axioms den_as_prod
#print axioms getD_eq
#print axioms map_range_getD
#print axioms periodic_cycle_ninth_cap
end CSAD18Wheel
