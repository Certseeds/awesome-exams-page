module

public import awesome_exams.ma117.midterm.y2021_fall.p2_5.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p2_5

open Filter Topology

public section

theorem p2_5 : p2_5_stmt := by
  let f : ℝ → ℝ := fun x => x + x * Real.sin (1 / x)
  change Tendsto (fun x => f x - (x + 1)) atTop (𝓝 0) ∧
    Tendsto (fun x => f x - (x + 1)) atBot (𝓝 0) ∧
    (¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L)) ∧
    Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 0)
  have hinv_top : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun x : ℝ => x⁻¹)
      tendsto_inv_atTop_zero ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact inv_ne_zero (ne_of_gt hx)
  have hinv_bot : Tendsto (fun x : ℝ => x⁻¹) atBot (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun x : ℝ => x⁻¹)
      tendsto_inv_atBot_zero ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    exact inv_ne_zero (ne_of_lt hx)
  have htop : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝[≠] (0 : ℝ)) := by
    simpa only [one_div] using hinv_top
  have hbot : Tendsto (fun x : ℝ => 1 / x) atBot (𝓝[≠] (0 : ℝ)) := by
    simpa only [one_div] using hinv_bot
  have hsin_aux : ∀ {l : Filter ℝ},
      Tendsto (fun x : ℝ => 1 / x) l (𝓝[≠] (0 : ℝ)) →
      Tendsto (fun x : ℝ => x * Real.sin (1 / x)) l (𝓝 1) := by
    intro l hl
    have hcomp : Tendsto (fun x : ℝ => Real.sin (1 / x) / (1 / x)) l (𝓝 1) :=
      Real.tendsto_sin_div_nhdsNE_zero.comp hl
    have heq : (fun x : ℝ => Real.sin (1 / x) / (1 / x))
        = fun x : ℝ => x * Real.sin (1 / x) := by
      funext x
      simp only [one_div, div_inv_eq_mul]
      ring
    rw [← heq]
    exact hcomp
  have h1 : Tendsto (fun x => f x - (x + 1)) atTop (𝓝 0) := by
    have h := (hsin_aux htop).sub_const (1 : ℝ)
    convert h using 1
    · funext x
      simp [f]
    · norm_num
  have h2 : Tendsto (fun x => f x - (x + 1)) atBot (𝓝 0) := by
    have h := (hsin_aux hbot).sub_const (1 : ℝ)
    convert h using 1
    · funext x
      simp [f]
    · norm_num
  have h3 : ¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hfx : Tendsto (fun x : ℝ => f x - x) atTop (𝓝 1) := by
      have h := h1.add_const (1 : ℝ)
      convert h using 1
      · funext x
        simp [f]
      · norm_num
    have hx : Tendsto (fun x : ℝ => x) atTop (𝓝 (L - 1)) := by
      have h := hL.sub hfx
      convert h using 1
      funext x
      simp [f]
    have hid : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
    exact (not_tendsto_nhds_of_tendsto_atTop hid (L - 1)) hx
  have h4 : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hx : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_right nhdsWithin_le_nhds
    have hb : Tendsto (fun x : ℝ => x * Real.sin (1 / x)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun x : ℝ => |x|)
      · filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul]
        simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (1 / x)) (abs_nonneg x)
      · simpa using hx.abs
    have h := hx.add hb
    simpa [f] using h
  exact ⟨h1, h2, h3, h4⟩

end

end awesome_exams.ma117.midterm.y2021_fall.p2_5
