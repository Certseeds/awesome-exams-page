module

public import awesome_exams.ma117.midterm.y2025_fall.p1_3.statement
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2025_fall.p1_3

open Filter Topology

public section

theorem p1_3_literal : p1_3_literal_stmt := by
  intro f hf0 hderiv
  have hslope : Tendsto (fun t : ℝ => f t / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := hderiv.tendsto_slope_zero
    simpa [hf0, smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  have hinv : Tendsto (fun x : ℝ => 1 / (3 * x)) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h3 : Tendsto (fun x : ℝ => 3 * x) atTop atTop :=
        tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
      have h4 : Tendsto (fun x : ℝ => (3 * x)⁻¹) atTop (𝓝 0) := h3.inv_tendsto_atTop
      simpa [one_div] using h4
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact ne_of_gt (one_div_pos.mpr (by positivity))
  have hcomp : Tendsto (fun x : ℝ => f (1 / (3 * x)) / (1 / (3 * x))) atTop (𝓝 1) :=
    hslope.comp hinv
  have hlim : Tendsto (fun x : ℝ => (2 / 3) * (f (1 / (3 * x)) / (1 / (3 * x))))
      atTop (𝓝 ((2 / 3) * 1)) :=
    Tendsto.const_mul (2 / 3) hcomp
  have heq : (fun x : ℝ => (2 / 3) * (f (1 / (3 * x)) / (1 / (3 * x)))) =ᶠ[atTop]
      (fun x : ℝ => 2 * x * f (1 / (3 * x))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx3 : (3 : ℝ) * x ≠ 0 := by positivity
    field_simp [hx3]
  have hfinal := hlim.congr' heq
  simpa using hfinal

theorem p1_3 : p1_3_stmt := by
  intro f hf0 hderiv
  have h := p1_3_literal f hf0 hderiv
  have hsq := h.pow 2
  convert hsq using 1
  norm_num

end

end awesome_exams.ma117.midterm.y2025_fall.p1_3
