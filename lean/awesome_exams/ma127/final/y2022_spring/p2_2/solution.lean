module

public import awesome_exams.ma127.final.y2022_spring.p2_2.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p2_2

open Filter
open scoped Topology

public section

private lemma norm_f22_le (p : ℝ × ℝ) : ‖f22 p‖ ≤ |p.1| := by
  rw [Real.norm_eq_abs]
  by_cases hden : p.1 ^ 2 + p.2 ^ 2 = 0
  · have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have hf : f22 p = 0 := by
      unfold f22
      rw [hden, h1]
      norm_num
    simp [hf, h1]
  · have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      have hnn : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
      exact lt_of_le_of_ne hnn (Ne.symm hden)
    have hsin : |Real.sin (p.1 * p.2 ^ 2)| ≤ |p.1 * p.2 ^ 2| := Real.abs_sin_le_abs
    have hsq : p.2 ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg p.1]
    have hratio : p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) ≤ 1 := by
      exact (div_le_one hpos).mpr hsq
    have hf : |f22 p| = |Real.sin (p.1 * p.2 ^ 2)| / (p.1 ^ 2 + p.2 ^ 2) := by
      unfold f22
      rw [abs_div, abs_of_pos hpos]
    rw [hf]
    calc
      |Real.sin (p.1 * p.2 ^ 2)| / (p.1 ^ 2 + p.2 ^ 2)
          ≤ |p.1 * p.2 ^ 2| / (p.1 ^ 2 + p.2 ^ 2) :=
            div_le_div_of_nonneg_right hsin hpos.le
      _ = |p.1| * p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg p.2)]
      _ = |p.1| * (p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2)) := by ring
      _ ≤ |p.1| * 1 :=
            mul_le_mul_of_nonneg_left hratio (abs_nonneg p.1)
      _ = |p.1| := mul_one _

theorem p2_2 : p2_2_stmt := by
  unfold p2_2_stmt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hup : Tendsto (fun p : ℝ × ℝ => |p.1|) (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℝ)) := by
    have hcont : Continuous (fun p : ℝ × ℝ => |p.1|) := continuous_abs.comp continuous_fst
    exact (by simpa using hcont.tendsto ((0 : ℝ), (0 : ℝ)) :
      Tendsto (fun p : ℝ × ℝ => |p.1|) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℝ))).mono_left
      nhdsWithin_le_nhds
  have hlow : Tendsto (fun _ : ℝ × ℝ => (0 : ℝ)) (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
    (Eventually.of_forall fun p => norm_nonneg (f22 p))
    (Eventually.of_forall norm_f22_le)

end

end awesome_exams.ma127.final.y2022_spring.p2_2
