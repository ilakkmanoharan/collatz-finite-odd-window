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
    have htwice : T (T n) = T n / 2 := by simp [T,hEven]
    rw [htwice,hs] at h2
    omega
  omega

-- Monotonicity of the correction factor, cross-multiplied.
theorem correction_ratio_antitone (x y : Nat) (h : y ≤ x) :
    (3*x+1)*y ≤ (3*y+1)*x := by
  calc
    (3*x+1)*y = 3*x*y+y := by simp [Nat.add_mul]
    _ ≤ 3*x*y+x := Nat.add_le_add_left h _
    _ = (3*y+1)*x := by simp [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

-- Independently checkable finite arithmetic helper; no cycle conclusion here.
theorem lower_wheel_formula (n i : Nat) (hn : n % 6 = 1 ∨ n % 6 = 5) :
    n + 6*(i/2) + (if i%2=0 then 0 else if n%6=1 then 4 else 2) ≥ n-1+3*i := by
  rcases hn with h | h <;> by_cases he : i%2=0 <;> simp [h,he] <;> omega

#print axioms odd_step_not_three
#print axioms step_preserves_not_three
#print axioms minimum_residue
#print axioms correction_ratio_antitone
#print axioms lower_wheel_formula
end CSAD18Wheel
