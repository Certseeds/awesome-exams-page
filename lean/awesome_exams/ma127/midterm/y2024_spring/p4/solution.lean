module

public import awesome_exams.ma127.midterm.y2024_spring.p4.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p4

@[expose] public section

private lemma deriv_y4_zero : deriv y4 0 = 0 := by
  unfold y4
  rw [Real.deriv_cos]
  simp

private lemma iteratedDeriv_y4_zero : iteratedDeriv 2 y4 0 = -1 := by
  have h1 : iteratedDeriv 1 y4 = deriv y4 := iteratedDeriv_one
  have h2 : deriv y4 = fun x : ℝ => -Real.sin x := by
    funext x
    unfold y4
    exact Real.deriv_cos
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, h1, h2]
  have h : HasDerivAt (fun x : ℝ => -Real.sin x) (-Real.cos (0 : ℝ)) 0 :=
    (Real.hasDerivAt_sin (0 : ℝ)).neg
  rw [h.deriv]
  norm_num

theorem p4 : p4_stmt := by
  unfold p4_stmt
  have hy0 : y4 0 = 1 := by
    unfold y4
    simp
  have hd0 : deriv y4 0 = 0 := deriv_y4_zero
  have hd2 : iteratedDeriv 2 y4 0 = -1 := iteratedDeriv_y4_zero
  refine ⟨hy0, hd0, hd2, ?_, ?_, ?_⟩ <;>
    simp [centerX4, centerY4, radius4, hy0, hd0, hd2, Real.one_rpow]

end

end awesome_exams.ma127.midterm.y2024_spring.p4
