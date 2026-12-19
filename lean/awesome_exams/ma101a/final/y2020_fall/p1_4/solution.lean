module

public import awesome_exams.ma101a.final.y2020_fall.p1_4.statement
import Mathlib.Analysis.Calculus.MeanValue

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2020_fall.p1_4

open Set
open scoped Topology NNReal

public section

/-- 第 1-4 题：导数有界推出函数一致连续（由中值定理得 Lipschitz）。 -/
theorem p1_4 : p1_4_stmt := by
  intro a b f _hab hdiff hbound
  obtain ⟨M, hM⟩ := hbound
  let C : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hdiff' : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x := hdiff
  have hbound' : ∀ x ∈ Set.Ioo a b, ‖deriv f x‖₊ ≤ C := by
    intro x hx
    apply NNReal.coe_le_coe.mp
    change ‖deriv f x‖ ≤ (max M 0 : ℝ)
    rw [Real.norm_eq_abs]
    exact (hM x hx).trans (le_max_left M 0)
  have hlip : LipschitzOnWith C f (Set.Ioo a b) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ) (G := ℝ) (s := Set.Ioo a b)
      (f := f) (C := C) hdiff' hbound' (convex_Ioo a b)
  exact hlip.uniformContinuousOn

end

end awesome_exams.ma101a.final.y2020_fall.p1_4
