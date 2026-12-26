module

public import awesome_exams.ma117.midterm.y2024_fall.p7.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p7

public section

theorem p7 : p7_stmt := by
  unfold p7_stmt
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold TangentCond
    norm_num
  · have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (-3 / 2) ^ 1) (-3 / 2) := by
      simpa using (hasDerivAt_pow 2 (-3 / 2))
    have h : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((2 * (-3 / 2) ^ 1) / 2) (-3 / 2) :=
      h2.div_const 2
    rw [h.deriv]
    norm_num
  · unfold tangentLine7
    norm_num
  · intro x
    unfold tangentLine7
    ring
  · intro x
    unfold tangentLine7
    ring
  · intro a x0 hane hcond
    unfold TangentCond at hcond
    dsimp only at hcond
    obtain ⟨h1, h2⟩ := hcond
    have hprod : x0 ^ 2 * (x0 + 3 / 2) = 0 := by nlinarith [h2]
    rcases mul_eq_zero.mp hprod with hx2 | hx32
    · have hx0 : x0 = 0 := by nlinarith [sq_nonneg x0, hx2]
      have h1' : (0 : ℝ) = a := by simpa [hx0] using h1
      exact absurd h1'.symm hane
    · have hx0 : x0 = -3 / 2 := by linarith
      have ha : a = -27 / 64 := by
        rw [hx0] at h1
        norm_num at h1
        linarith [h1]
      exact ⟨ha, hx0⟩

end

end awesome_exams.ma117.midterm.y2024_fall.p7
