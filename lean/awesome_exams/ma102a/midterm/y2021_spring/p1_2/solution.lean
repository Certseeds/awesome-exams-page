module

public import awesome_exams.ma102a.midterm.y2021_spring.p1_2.statement
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2021_spring.p1_2

open Filter
open scoped Topology

public section

private lemma tendsto_fst_atTop : Tendsto (fun p : ℝ × ℝ => p.1) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b, (0 : ℝ))] with p hp
  exact (Prod.le_def.mp hp).1

private lemma tendsto_exp_inner : Tendsto
    (fun p : ℝ × ℝ => Real.log (1 + 1 / p.1) * (p.1 / (p.1 + p.2))) atTop (𝓝 0) := by
  have hx_atTop := tendsto_fst_atTop
  have hinv : Tendsto (fun p : ℝ × ℝ => 1 / p.1) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hx_atTop
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [eventually_ge_atTop ((1 : ℝ), (0 : ℝ))] with p hp
    obtain ⟨hx, hy⟩ := Prod.le_def.mp hp
    have hxpos : 0 < p.1 := lt_of_lt_of_le one_pos hx
    apply mul_nonneg
    · apply Real.log_nonneg
      have : 0 ≤ 1 / p.1 := by positivity
      linarith
    · exact div_nonneg (by linarith) (by linarith)
  · filter_upwards [eventually_ge_atTop ((1 : ℝ), (0 : ℝ))] with p hp
    obtain ⟨hx, hy⟩ := Prod.le_def.mp hp
    have hxpos : 0 < p.1 := lt_of_lt_of_le one_pos hx
    have hsumpos : 0 < p.1 + p.2 := by linarith
    have hlog_le : Real.log (1 + 1 / p.1) ≤ 1 / p.1 := by
      have h := Real.log_le_sub_one_of_pos (x := 1 + 1 / p.1) (by positivity)
      linarith
    have hratio_le : p.1 / (p.1 + p.2) ≤ 1 := (div_le_one hsumpos).2 (by linarith)
    have hlog_nonneg : 0 ≤ Real.log (1 + 1 / p.1) := by
      apply Real.log_nonneg
      have : 0 ≤ 1 / p.1 := by positivity
      linarith
    calc Real.log (1 + 1 / p.1) * (p.1 / (p.1 + p.2))
        ≤ (1 / p.1) * (p.1 / (p.1 + p.2)) :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ ≤ (1 / p.1) * 1 := mul_le_mul_of_nonneg_left hratio_le (by positivity)
      _ = 1 / p.1 := mul_one _

theorem p1_2 : p1_2_stmt := by
  have h0 : Tendsto
      (fun p : ℝ × ℝ => Real.exp (Real.log (1 + 1 / p.1) * (p.1 / (p.1 + p.2))))
      atTop (𝓝 (1 : ℝ)) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp tendsto_exp_inner
  refine Filter.Tendsto.congr' ?_ h0
  filter_upwards [eventually_ge_atTop ((1 : ℝ), (0 : ℝ))] with p hp
  have hx : 0 < 1 + 1 / p.1 := by
    have hp1 : (1 : ℝ) ≤ p.1 := (Prod.le_def.mp hp).1
    have hxpos : 0 < p.1 := lt_of_lt_of_le one_pos hp1
    have : 0 < 1 / p.1 := by positivity
    linarith
  exact (Real.rpow_def_of_pos hx _).symm

end

end awesome_exams.ma102a.midterm.y2021_spring.p1_2
