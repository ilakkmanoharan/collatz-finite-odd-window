module

public import Init

public section

/-!
# A synchronized inverse family for Collatz

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
ORCID 0009-0008-8073-5416. OpenAI Codex assisted with proof development and
formalization. The two allowable inverse exponents modulo 9 are classical,
as in Crandall (1978), Lemma 5.2.
-/

set_option autoImplicit false

namespace CollatzQuota

@[expose] def shortcut (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

@[expose] def ordinary (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

@[expose] def iterate (step : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | j + 1 => step (iterate step x j)

@[expose] def oddCount (x : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => oddCount x j + (if iterate shortcut x j % 2 = 0 then 0 else 1)

inductive Digit where
  | even | left | right
  deriving DecidableEq

@[expose] def exponent (x : Nat) (side : Bool) : Nat :=
  match x % 9 with
  | 1 => if side then 4 else 2
  | 2 => if side then 3 else 1
  | 4 => if side then 6 else 2
  | 5 => if side then 5 else 3
  | 7 => if side then 6 else 4
  | 8 => if side then 5 else 1
  | _ => 1

@[expose] def oddChild (x p : Nat) : Nat :=
  2 ^ (6 - p) * ((2 ^ p * x - 1) / 3)

@[expose] def child (x : Nat) : Digit → Nat
  | .even => 64 * x
  | .left => oddChild x (exponent x false)
  | .right => oddChild x (exponent x true)

@[expose] def cost : Digit → Nat
  | .even => 0
  | _ => 1

@[expose] def seed : List Digit → Nat
  | [] => 5
  | d :: w => child (seed w) d

@[expose] def weight : List Digit → Nat
  | [] => 0
  | d :: w => cost d + weight w

theorem shortcut_clock (w : List Digit) :
    iterate shortcut (seed w) (6 * w.length) = 5 ∧
    oddCount (seed w) (6 * w.length) = weight w := by
  sorry

theorem six_step_quota (w : List Digit) (k : Nat) : oddCount (seed w) (6 * k) ≤ 3 * k := by
  sorry

theorem odd_step_quota (w : List Digit) (k : Nat) :
    oddCount (seed w) (1200 * k) ≤ 600 * k := by
  sorry

theorem exact_stopping_time (w : List Digit) :
    iterate ordinary (seed w) (6 * w.length + weight w + 5) = 1 ∧
    ∀ t < 6 * w.length + weight w + 5, iterate ordinary (seed w) t ≠ 1 := by
  sorry

theorem seeds_distinct {u v : List Digit} (hl : u.length = v.length)
    (hs : seed u = seed v) : u = v := by
  sorry

theorem weighted_size (w : List Digit) :
    3 ^ weight w * seed w ≤ 5 * 64 ^ w.length := by
  sorry

theorem lower_size (w : List Digit) : 5 * 16 ^ w.length ≤ seed w := by
  sorry

theorem stopping_time_bound (w : List Digit) :
    ∃ t ≤ 7 * w.length + 5, iterate ordinary (seed w) t = 1 := by
  sorry

end CollatzQuota
