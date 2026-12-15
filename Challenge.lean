module

public import Init

public section

/-!
# Finite odd-count criteria for Collatz descent

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
ORCID 0009-0008-8073-5416.

For the shortcut map, an even input is halved and an odd input is sent to
`(3 * x + 1) / 2`. The odd-count statistic counts odd inputs among the first
`j` iterates, including the starting value when `j > 0`.
-/

set_option autoImplicit false

namespace CollatzOddArithmetic

/-- One shortcut step, on natural numbers. -/
@[expose] def shortcut (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Apply `step` exactly `j` times to `x`. -/
@[expose] def iterate (step : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | j + 1 => step (iterate step x j)

/-- The number of odd inputs in the first `j` shortcut steps from `x`. -/
@[expose] def oddCount (x : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => oddCount x j + (if iterate shortcut x j % 2 = 0 then 0 else 1)

/-- A dyadic size bound and the odd-step quota force a visit to a state below 500. -/
theorem dyadic_window_forces_below {x k : Nat}
    (hsize : x < 500 * 2 ^ k) (hodd : oddCount x (1200 * k) ≤ 756 * k) :
    ∃ j ≤ 1200 * k, iterate shortcut x j < 500 := by
  sorry

/-- A nonempty window meeting the quota forces strict descent from a seed at least 500. -/
theorem positive_window_forces_descent {x k : Nat}
    (hx : 500 ≤ x) (hk : 0 < k) (hodd : oddCount x (1200 * k) ≤ 756 * k) :
    ∃ j ≤ 1200 * k, iterate shortcut x j < x := by
  sorry

end CollatzOddArithmetic
