module

public import Init

public section

/-!
# Finite odd-count criteria for Collatz descent

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
ORCID 0009-0008-8073-5416. OpenAI Codex assisted proof development,
formalization, drafting, and the port of the standalone Lean proof.

Adapted from the finite-window results in the published preprint
*Analytic Collatz Reductions and Finite Descent Certificates* and its
pinned Lean source accompanying Left to Solve research PR #289230.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 1200

namespace CollatzWindowArithmetic

theorem sequence_envelope (M j : Nat) (y o : Nat → Nat)
    (h0 : o 0 = 0)
    (hstep : ∀ i < j,
      (o (i + 1) = o i ∧ 2 * y (i + 1) = y i) ∨
      (o (i + 1) = o i + 1 ∧ (2 * M) * y (i + 1) ≤ y i * (3 * M + 1))) :
    y j * (2 ^ j * M ^ o j) ≤ y 0 * (3 * M + 1) ^ o j := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    have hprev := ih (fun i hi => hstep i (Nat.lt_trans hi (Nat.lt_succ_self j)))
    rcases hstep j (Nat.lt_succ_self j) with ⟨ho, he⟩ | ⟨ho, hw⟩
    · calc
        _ = (2 * y (j + 1)) * (2 ^ j * M ^ o j) := by
          rw [ho, Nat.pow_succ]; ac_rfl
        _ = y j * (2 ^ j * M ^ o j) := by rw [he]
        _ ≤ y 0 * (3 * M + 1) ^ o j := hprev
        _ = _ := by rw [ho]
    · calc
        _ = ((2 * M) * y (j + 1)) * (2 ^ j * M ^ o j) := by
          simp only [ho, Nat.pow_succ]
          ac_rfl
        _ ≤ (y j * (3 * M + 1)) * (2 ^ j * M ^ o j) := Nat.mul_le_mul_right _ hw
        _ = (3 * M + 1) * (y j * (2 ^ j * M ^ o j)) := by ac_rfl
        _ ≤ (3 * M + 1) * (y 0 * (3 * M + 1) ^ o j) := Nat.mul_le_mul_left _ hprev
        _ = _ := by rw [ho, Nat.pow_succ]; ac_rfl

theorem below_of_envelope {M p q k : Nat} {y o : Nat → Nat}
    (h0 : o 0 = 0)
    (hstep : ∀ i < q * k, M ≤ y i →
      (o (i + 1) = o i ∧ 2 * y (i + 1) = y i) ∨
      (o (i + 1) = o i + 1 ∧ (2 * M) * y (i + 1) ≤ y i * (3 * M + 1)))
    (hfactor : 2 * (3 * M + 1) ^ p ≤ 2 ^ q * M ^ p)
    (hsize : y 0 < M * 2 ^ k)
    (hodd : o (q * k) ≤ p * k) :
    ∃ j ≤ q * k, y j < M := by
  apply Classical.byContradiction
  intro h
  have hlarge : ∀ i ≤ q * k, M ≤ y i := by
    intro i hi
    exact Nat.le_of_not_gt (fun hm => h ⟨i, hi, hm⟩)
  let d := p * k - o (q * k)
  let C := 3 * M + 1
  have hsum : o (q * k) + d = p * k := by dsimp [d]; omega
  have hMC : M ≤ C := by dsimp [C]; omega
  have hbound : y (q * k) * (2 ^ (q * k) * M ^ o (q * k)) ≤ y 0 * C ^ o (q * k) :=
    sequence_envelope M (q * k) y o h0 (fun i hi => hstep i hi (hlarge i (Nat.le_of_lt hi)))
  have hpowM : M ^ d ≤ C ^ d := Nat.pow_le_pow_left hMC d
  have hfactorK := Nat.pow_le_pow_left hfactor k
  have hfactor' : 2 ^ k * C ^ (p * k) ≤ 2 ^ (q * k) * M ^ (p * k) := by
    simpa only [Nat.mul_pow, ← Nat.pow_mul] using hfactorK
  have hscaled : (2 ^ k * y (q * k)) * C ^ (p * k) ≤ y 0 * C ^ (p * k) := by
    calc
      _ = y (q * k) * (2 ^ k * C ^ (p * k)) := by ac_rfl
      _ ≤ y (q * k) * (2 ^ (q * k) * M ^ (p * k)) := Nat.mul_le_mul_left _ hfactor'
      _ = (y (q * k) * (2 ^ (q * k) * M ^ o (q * k))) * M ^ d := by
        rw [← hsum, Nat.pow_add]; ac_rfl
      _ ≤ (y 0 * C ^ o (q * k)) * M ^ d := Nat.mul_le_mul_right _ hbound
      _ ≤ (y 0 * C ^ o (q * k)) * C ^ d := Nat.mul_le_mul_left _ hpowM
      _ = _ := by rw [← hsum, Nat.pow_add]; ac_rfl
  have hCpos : 0 < C ^ (p * k) := Nat.pow_pos (by dsimp [C]; omega)
  have hy : 2 ^ k * y (q * k) ≤ y 0 := Nat.le_of_mul_le_mul_right hscaled hCpos
  have hMy : M ≤ y (q * k) := hlarge (q * k) (Nat.le_refl _)
  have hlo : M * 2 ^ k ≤ y 0 := by
    rw [Nat.mul_comm M (2 ^ k)]
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ k) hMy) hy
  exact (Nat.not_lt_of_ge hlo) hsize

end CollatzWindowArithmetic

open CollatzWindowArithmetic

namespace CollatzOddArithmetic

@[expose] def shortcut (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

@[expose] def iterate (step : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | j + 1 => step (iterate step x j)

@[expose] def oddCount (x : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => oddCount x j + (if iterate shortcut x j % 2 = 0 then 0 else 1)

private theorem step_estimate (M x j : Nat) (hM : M ≤ iterate shortcut x j) :
    (oddCount x (j + 1) = oddCount x j ∧
      2 * iterate shortcut x (j + 1) = iterate shortcut x j) ∨
    (oddCount x (j + 1) = oddCount x j + 1 ∧
      (2 * M) * iterate shortcut x (j + 1) ≤ iterate shortcut x j * (3 * M + 1)) := by
  let y := iterate shortcut x j
  by_cases hy : y % 2 = 0
  · left
    constructor
    · change oddCount x j + (if y % 2 = 0 then 0 else 1) = oddCount x j
      simp [hy]
    · change 2 * shortcut y = y
      simp only [shortcut, ite_eq_left hy]
      omega
  · right
    constructor
    · change oddCount x j + (if y % 2 = 0 then 0 else 1) = oddCount x j + 1
      rw [ite_eq_right hy]
    · change (2 * M) * shortcut y ≤ y * (3 * M + 1)
      have hs : 2 * shortcut y = 3 * y + 1 := by
        simp only [shortcut, ite_eq_right hy]
        omega
      calc
        _ = M * (2 * shortcut y) := by ac_rfl
        _ = M * (3 * y + 1) := by rw [hs]
        _ = 3 * M * y + M := by simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
        _ ≤ 3 * M * y + y := Nat.add_le_add_left hM _
        _ = _ := by simp only [Nat.mul_add, Nat.mul_one]; ac_rfl

/-- Pointwise integer orbit-product upper bound. -/
theorem shortcut_envelope (M x j : Nat) (hM : ∀ i < j, M ≤ iterate shortcut x i) :
    iterate shortcut x j * (2 ^ j * M ^ oddCount x j) ≤ x * (3 * M + 1) ^ oddCount x j :=
  sequence_envelope M j (iterate shortcut x) (oddCount x) rfl
    (fun i hi => step_estimate M x i (hM i hi))

set_option maxHeartbeats 0 in
/-- The exact ratio holds for the 1200-step block and the 756-odd quota. -/
theorem ratio_margin : 2 * (1501 : Nat) ^ 756 ≤ 2 ^ 1200 * 500 ^ 756 := by
  decide

private theorem ratio_margin_at (M : Nat) (hM : 500 ≤ M) :
    2 * (3 * M + 1) ^ 756 ≤ 2 ^ 1200 * M ^ 756 := by
  have hcross : 500 * (3 * M + 1) ≤ 1501 * M := by omega
  have hpow := Nat.pow_le_pow_left hcross 756
  have hscaled : (2 * (3 * M + 1) ^ 756) * 500 ^ 756 ≤
      (2 ^ 1200 * M ^ 756) * 500 ^ 756 := by
    calc
      _ = 2 * (500 * (3 * M + 1)) ^ 756 := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ 2 * (1501 * M) ^ 756 := Nat.mul_le_mul_left _ hpow
      _ = (2 * 1501 ^ 756) * M ^ 756 := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ (2 ^ 1200 * 500 ^ 756) * M ^ 756 := Nat.mul_le_mul_right _ ratio_margin
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hscaled (Nat.pow_pos (by decide))

theorem dyadic_window_forces_below {x k : Nat}
    (hsize : x < 500 * 2 ^ k) (hodd : oddCount x (1200 * k) ≤ 756 * k) :
    ∃ j ≤ 1200 * k, iterate shortcut x j < 500 :=
  below_of_envelope (y := iterate shortcut x) (o := oddCount x) (M := 500)
    (p := 756) (q := 1200) (k := k) rfl (fun i _ hi => step_estimate 500 x i hi)
    ratio_margin hsize hodd

/-- Any nonempty window meeting the quota certifies strict descent from a seed at least 500. -/
theorem positive_window_forces_descent {x k : Nat}
    (hx : 500 ≤ x) (hk : 0 < k) (hodd : oddCount x (1200 * k) ≤ 756 * k) :
    ∃ j ≤ 1200 * k, iterate shortcut x j < x := by
  have hp : 1 < (2 : Nat) ^ k := Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1 < (2 : Nat))
  have hsize : x < x * 2 ^ k := by
    simpa using Nat.mul_lt_mul_of_pos_left hp (by omega : 0 < x)
  exact below_of_envelope (y := iterate shortcut x) (o := oddCount x) (M := x)
    (p := 756) (q := 1200) (k := k) rfl (fun i _ hi => step_estimate x x i hi)
    (ratio_margin_at x hx) hsize hodd

end CollatzOddArithmetic

#print axioms CollatzOddArithmetic.dyadic_window_forces_below
#print axioms CollatzOddArithmetic.positive_window_forces_descent
