module

public import awesome_exams.ma117.midterm.y2019_fall.p1_1.statement

import Mathlib.Analysis.Calculus.MeanValue

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p1_1

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  intro f hdiff hM
  rcases hM with ⟨M, hM⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM _ hhalf)
  have hdiffAt : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x := by
    intro x hx
    exact (hdiff x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  refine ⟨|f (1 / 2)| + M, ?_⟩
  intro x hx
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y hy => hdiffAt y hy)
    (fun y hy => by simpa [Real.norm_eq_abs] using hM y hy)
    (convex_Ioo 0 1) hhalf hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hdist : |(1 / 2 : ℝ) - x| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have habs1 : |f (1 / 2) - f x| ≤ M * (1 / 2) := by
    calc
      |f (1 / 2) - f x| ≤ M * |(1 / 2 : ℝ) - x| := by simpa [abs_sub_comm] using hmvt
      _ ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left hdist hM0
  have habs2 : |f x| ≤ |f (1 / 2) - f x| + |f (1 / 2)| := by
    have := abs_add_le (f x - f (1 / 2)) (f (1 / 2))
    simpa [sub_add_cancel, abs_sub_comm] using this
  linarith

end

end awesome_exams.ma117.midterm.y2019_fall.p1_1
