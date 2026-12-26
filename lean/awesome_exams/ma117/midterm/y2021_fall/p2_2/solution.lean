module

public import awesome_exams.ma117.midterm.y2021_fall.p2_2.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p2_2

open Filter Topology

public section

theorem p2_2 : p2_2_stmt := by
  let P : ℕ → ℝ → ℝ := fun n x => ∏ k ∈ Finset.range (n + 1), (x + (k : ℝ))
  have hall : ∀ n : ℕ, HasDerivAt (P n) (n.factorial : ℝ) 0 := by
    intro n
    induction n with
    | zero =>
      have hP0 : P 0 = fun x : ℝ => x := by
        funext x
        simp [P]
      rw [hP0]
      simp only [Nat.factorial_zero, Nat.cast_one]
      exact hasDerivAt_id (0 : ℝ)
    | succ n ih =>
      have hPs : P (n + 1) = fun x : ℝ => P n x * (x + ((n + 1 : ℕ) : ℝ)) := by
        funext x
        simp [P, Finset.prod_range_succ]
      have hx : HasDerivAt (fun x : ℝ => x + ((n + 1 : ℕ) : ℝ)) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).add_const ((n + 1 : ℕ) : ℝ)
      have hmul := ih.mul hx
      have hPz : P n 0 = 0 := by
        simp only [P]
        exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos n)) (by simp)
      rw [hPz] at hmul
      simp only [zero_mul, zero_add, add_zero] at hmul
      have hfact : ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ)) = ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [hfact] at hmul
      rw [hPs]
      exact hmul
  intro n
  simpa [P] using (hall n).deriv

end

end awesome_exams.ma117.midterm.y2021_fall.p2_2
