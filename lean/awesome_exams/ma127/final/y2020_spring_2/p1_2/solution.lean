module

public import awesome_exams.ma127.final.y2020_spring_2.p1_2.statement

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p1_2

public section

private lemma deriv_sq : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
  funext t
  simp

private lemma deriv_cube : deriv (fun t : ℝ => t ^ 3) = fun t => 3 * t ^ 2 := by
  funext t
  simp

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt claim1_2 parametricSecondDeriv
  intro h
  have hcont_sq : ContDiff ℝ 2 (fun t : ℝ => t ^ 2) := contDiff_id.pow 2
  have hcont_cube : ContDiff ℝ 2 (fun t : ℝ => t ^ 3) := contDiff_id.pow 3
  have hne_sq : deriv (fun t : ℝ => t ^ 2) 1 ≠ 0 := by
    rw [deriv_sq]
    norm_num
  have hne_dsq : deriv (deriv (fun t : ℝ => t ^ 2)) 1 ≠ 0 := by
    rw [deriv_sq]
    simp
  have h1 := h (fun t : ℝ => t ^ 2) (fun t : ℝ => t ^ 3) 1
    ⟨hcont_sq, hcont_cube⟩ hne_sq hne_dsq
  rw [deriv_sq, deriv_cube] at h1
  have hquot :
      deriv (fun u : ℝ => 3 * u ^ 2 / (2 * u)) 1 = (3 : ℝ) / 2 := by
    have hev : (fun u : ℝ => 3 * u ^ 2 / (2 * u)) =ᶠ[nhds (1 : ℝ)]
        (fun u : ℝ => ((3 : ℝ) / 2) * u) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with u hu
      have hu0 : u ≠ 0 := ne_of_gt hu
      field_simp [hu0]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun u : ℝ => ((3 : ℝ) / 2) * u) ((3 : ℝ) / 2) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul ((3 : ℝ) / 2)
    exact hd.deriv
  rw [hquot] at h1
  simp at h1
  norm_num at h1

end

end awesome_exams.ma127.final.y2020_spring_2.p1_2
