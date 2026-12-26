module

public import awesome_exams.ma117.midterm.y2022_fall.p2_2.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p2_2

open Filter Topology MeasureTheory

public section

private lemma hasDerivAt_cubic (x0 : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 3 - 3 * x) (3 * x0 ^ 2 - 3) x0 := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x0 ^ 2) x0 := by
    simpa using hasDerivAt_pow 3 x0
  have h2 : HasDerivAt (fun x : ℝ => 3 * x) 3 x0 := by
    simpa using (hasDerivAt_id x0).const_mul 3
  convert h1.sub h2 using 1

theorem p2_2 : p2_2_stmt := by
  intro b
  constructor
  · rintro ⟨x0, h9, hline⟩
    have hd := hasDerivAt_cubic x0
    have hd9 : 3 * x0 ^ 2 - 3 = 9 := hd.unique h9
    have hx2 : x0 ^ 2 = 4 := by linarith
    have hx : x0 = 2 ∨ x0 = -2 := by
      have hprod : (x0 - 2) * (x0 + 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp hprod with h | h
      · left; linarith
      · right; linarith
    rcases hx with rfl | rfl
    · right
      norm_num at hline ⊢
      linarith
    · left
      norm_num at hline ⊢
      linarith
  · rintro (rfl | rfl)
    · refine ⟨-2, ?_, ?_⟩
      · have h := hasDerivAt_cubic (-2)
        norm_num at h
        exact h
      · norm_num
    · refine ⟨2, ?_, ?_⟩
      · have h := hasDerivAt_cubic 2
        norm_num at h
        exact h
      · norm_num

end

end awesome_exams.ma117.midterm.y2022_fall.p2_2
