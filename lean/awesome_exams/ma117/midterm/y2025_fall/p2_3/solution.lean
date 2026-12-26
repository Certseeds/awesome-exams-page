module

public import awesome_exams.ma117.midterm.y2025_fall.p2_3.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2025_fall.p2_3

open Filter Topology

public section

private lemma f23_eq (x : ℝ) (hx : x ≠ 0) :
    f23 x = x - 1 / x + x * Real.sin (1 / x) := by
  unfold f23
  field_simp [hx]

theorem p2_3 : p2_3_stmt := by
  have hneg_left : Tendsto (fun x : ℝ => -1 / x) (𝓝[<] (0 : ℝ)) atTop := by
    have h : Tendsto (fun x : ℝ => -(x⁻¹)) (𝓝[<] (0 : ℝ)) atTop :=
      tendsto_neg_atTop_iff.mpr tendsto_inv_nhdsLT_zero
    simpa [one_div, neg_div] using h
  have hneg_right : Tendsto (fun x : ℝ => -1 / x) (𝓝[>] (0 : ℝ)) atBot := by
    have h : Tendsto (fun x : ℝ => -(x⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
      tendsto_neg_atBot_iff.mpr tendsto_inv_nhdsGT_zero
    simpa [one_div, neg_div] using h
  have hsmall_left : Tendsto (fun x : ℝ => x + x * Real.sin (1 / x)) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    have hx_abs : Tendsto (fun x : ℝ => |x|) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hsin : Tendsto (fun x : ℝ => x * Real.sin (1 / x)) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm' (Filter.Eventually.of_forall fun x => ?_) hx_abs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)
    have hx0 : Tendsto (fun x : ℝ => x) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
      (continuous_id.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
    simpa using hx0.add hsin
  have hsmall_right : Tendsto (fun x : ℝ => x + x * Real.sin (1 / x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hx_abs : Tendsto (fun x : ℝ => |x|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hsin : Tendsto (fun x : ℝ => x * Real.sin (1 / x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm' (Filter.Eventually.of_forall fun x => ?_) hx_abs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)
    have hx0 : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (continuous_id.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using hx0.add hsin
  have h1 : Tendsto f23 (𝓝[<] (0 : ℝ)) atTop := by
    have htotal : Tendsto (fun x : ℝ => -1 / x + (x + x * Real.sin (1 / x)))
        (𝓝[<] (0 : ℝ)) atTop := hneg_left.atTop_add hsmall_left
    refine htotal.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [f23_eq x (ne_of_lt hx)]
    ring
  have h2 : Tendsto f23 (𝓝[>] (0 : ℝ)) atBot := by
    have htotal : Tendsto (fun x : ℝ => -1 / x + (x + x * Real.sin (1 / x)))
        (𝓝[>] (0 : ℝ)) atBot := hneg_right.atBot_add hsmall_right
    refine htotal.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [f23_eq x (ne_of_gt hx)]
    ring
  have hinv_atTop : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa [one_div] using (tendsto_inv_atTop_zero :
        Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_ne_zero one_ne_zero (ne_of_gt hx)
  have hinv_atBot : Tendsto (fun x : ℝ => 1 / x) atBot (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa [one_div] using (tendsto_inv_atBot_zero :
        Tendsto (fun x : ℝ => x⁻¹) atBot (𝓝 0))
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      exact div_ne_zero one_ne_zero (ne_of_lt hx)
  have hsin_atTop : Tendsto (fun x : ℝ => x * Real.sin (1 / x)) atTop (𝓝 1) := by
    have hcomp := Real.tendsto_sin_div_nhdsNE_zero.comp hinv_atTop
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    simp only [Function.comp_apply]
    field_simp [hxne]
  have hsin_atBot : Tendsto (fun x : ℝ => x * Real.sin (1 / x)) atBot (𝓝 1) := by
    have hcomp := Real.tendsto_sin_div_nhdsNE_zero.comp hinv_atBot
    refine hcomp.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    have hxne : x ≠ 0 := ne_of_lt hx
    simp only [Function.comp_apply]
    field_simp [hxne]
  have h3 : Tendsto (fun x : ℝ => f23 x - (x + 1)) atTop (𝓝 0) := by
    have hinv0 : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_inv_atTop_zero :
        Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
    have hH : Tendsto (fun x : ℝ => x * Real.sin (1 / x) - 1 / x - 1) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have h := (hsin_atTop.sub hinv0).sub hconst
      simpa using h
    refine hH.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [f23_eq x (ne_of_gt hx)]
    ring
  have h4 : Tendsto (fun x : ℝ => f23 x - (x + 1)) atBot (𝓝 0) := by
    have hinv0 : Tendsto (fun x : ℝ => 1 / x) atBot (𝓝 0) := by
      simpa [one_div] using (tendsto_inv_atBot_zero :
        Tendsto (fun x : ℝ => x⁻¹) atBot (𝓝 0))
    have hH : Tendsto (fun x : ℝ => x * Real.sin (1 / x) - 1 / x - 1) atBot (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atBot (𝓝 1) := tendsto_const_nhds
      have h := (hsin_atBot.sub hinv0).sub hconst
      simpa using h
    refine hH.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    rw [f23_eq x (ne_of_lt hx)]
    ring
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    have hlow : ∀ᶠ x in atTop, x < f23 x := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
        isOpen_Ioo.mem_nhds (by norm_num)
      filter_upwards [h3.eventually hmem] with x hx
      linarith [hx.1]
    have hhigh : ∀ᶠ x in atTop, f23 x < L + 1 :=
      hL.eventually (isOpen_Iio.mem_nhds (by linarith : L < L + 1))
    have hev : ∀ᶠ x in atTop, x < f23 x ∧ f23 x < L + 1 ∧ L + 1 < x := by
      filter_upwards [hlow, hhigh, eventually_gt_atTop (L + 1)] with x hx1 hx2 hx3
      exact ⟨hx1, hx2, hx3⟩
    obtain ⟨x, hx1, hx2, hx3⟩ := hev.exists
    linarith
  · rintro ⟨L, hL⟩
    have hlow : ∀ᶠ x in atBot, x < f23 x := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
        isOpen_Ioo.mem_nhds (by norm_num)
      filter_upwards [h4.eventually hmem] with x hx
      linarith [hx.1]
    have hhigh : ∀ᶠ x in atBot, f23 x < x + 2 := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
        isOpen_Ioo.mem_nhds (by norm_num)
      filter_upwards [h4.eventually hmem] with x hx
      linarith [hx.2]
    have hLlow : ∀ᶠ x in atBot, L - 1 < f23 x :=
      hL.eventually (isOpen_Ioi.mem_nhds (by linarith : L - 1 < L))
    have hev : ∀ᶠ x in atBot, x < f23 x ∧ f23 x < x + 2 ∧ L - 1 < f23 x ∧ x < L - 3 := by
      filter_upwards [hlow, hhigh, hLlow, eventually_lt_atBot (L - 3)] with x hx1 hx2 hx3 hx4
      exact ⟨hx1, hx2, hx3, hx4⟩
    obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hev.exists
    linarith

end

end awesome_exams.ma117.midterm.y2025_fall.p2_3
