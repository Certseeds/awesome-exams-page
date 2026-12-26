module

public import awesome_exams.ma117.midterm.y2022_fall.p1_4.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p1_4

open Filter Topology MeasureTheory

public section

private lemma tendsto_one_sub_cos_div_sq :
    Tendsto (fun t : ℝ => (1 - Real.cos t) / t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
  have hlin : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => t) (0 : ℝ) := by
      have hc := continuous_id.continuousAt (x := (0 : ℝ))
      convert hc using 1
      funext x; rfl
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hdiv0 : Tendsto (fun t : ℝ => t / 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := hlin.div_const 2
    simpa using h
  have hdiv : Tendsto (fun t : ℝ => t / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hdiv0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    intro h
    have h' : t / 2 = 0 := h
    apply ht0
    linarith
  have hcomp : Tendsto (fun t : ℝ => Real.sin (t / 2) / (t / 2)) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hdiv
  have hsq : Tendsto (fun t : ℝ => (Real.sin (t / 2) / (t / 2)) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := hcomp.pow 2
    simpa using h
  have hmul : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * (Real.sin (t / 2) / (t / 2)) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have h := hsq.const_mul (1 / 2 : ℝ)
    simpa using h
  have heq : (fun t : ℝ => (1 / 2 : ℝ) * (Real.sin (t / 2) / (t / 2)) ^ 2)
      =ᶠ[𝓝[≠] (0 : ℝ)] fun t : ℝ => (1 - Real.cos t) / t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have ht2 : t / 2 ≠ 0 := by
      intro h
      apply ht0
      linarith
    have hcos : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h
      exact h
    have hnum : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      rw [hcos]
      have hs := Real.sin_sq (t / 2)
      linarith
    rw [hnum]
    field_simp [ht0, ht2]
  exact Filter.Tendsto.congr' heq hmul

theorem p1_4 : p1_4_stmt := by
  have hf0 : f14 (0 : ℝ) = 0 := by simp [f14]
  have hright : Tendsto f14 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := Real.tendsto_one_sub_cos_div_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    have heq : (fun x : ℝ => (1 - Real.cos x) / x) =ᶠ[𝓝[>] (0 : ℝ)] f14 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      simp [f14, hx0]
    exact Filter.Tendsto.congr' heq h
  have hleft : Tendsto f14 (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    have hxlim : Tendsto (fun x : ℝ => |x|) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      have h : ContinuousAt (fun x : ℝ => |x|) (0 : ℝ) := by
        simpa using continuous_abs.continuousAt (x := (0 : ℝ))
      have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := (Set.Iio (0 : ℝ))))
      simpa using this
    have hg : Tendsto (fun x : ℝ => x * Real.sin (1 / (x - 1))) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun x : ℝ => |x|) ?_ hxlim
      intro x
      rw [Real.norm_eq_abs, abs_mul]
      have hsin : |Real.sin (1 / (x - 1))| ≤ 1 := Real.abs_sin_le_one _
      calc |x| * |Real.sin (1 / (x - 1))| ≤ |x| * 1 :=
            mul_le_mul_of_nonneg_left hsin (abs_nonneg x)
        _ = |x| := mul_one _
    have heq : f14 =ᶠ[𝓝[<] (0 : ℝ)] fun x : ℝ => x * Real.sin (1 / (x - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x < 0 := Set.mem_Iio.mp hx
      have hnot : ¬ 0 < x := by linarith
      simp [f14, hnot]
    exact Filter.Tendsto.congr' heq.symm hg
  have hcont : ContinuousAt f14 (0 : ℝ) := by
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · rw [← continuousWithinAt_Iio_iff_Iic]
      change Tendsto f14 (𝓝[<] (0 : ℝ)) (𝓝 (f14 0))
      rw [hf0]
      exact hleft
    · rw [← continuousWithinAt_Ioi_iff_Ici]
      change Tendsto f14 (𝓝[>] (0 : ℝ)) (𝓝 (f14 0))
      rw [hf0]
      exact hright
  refine ⟨hcont, ?_⟩
  intro hdiff
  have hderiv : HasDerivAt f14 (deriv f14 0) 0 := hdiff.hasDerivAt
  set d : ℝ := deriv f14 0
  have hRslope : Tendsto (fun t : ℝ => t⁻¹ • (f14 (0 + t) - f14 0))
      (𝓝[>] (0 : ℝ)) (𝓝 d) :=
    hderiv.tendsto_slope_zero_right
  have hRtarget : Tendsto (fun t : ℝ => t⁻¹ • (f14 (0 + t) - f14 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have hcos : Tendsto (fun t : ℝ => (1 - Real.cos t) / t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) :=
      tendsto_one_sub_cos_div_sq.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    have heq : (fun t : ℝ => (1 - Real.cos t) / t ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t : ℝ => t⁻¹ • (f14 (0 + t) - f14 0) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hft : f14 (0 + t) = (1 - Real.cos t) / t := by simp [f14, ht0]
      rw [hf0, hft, smul_eq_mul]
      field_simp [ne_of_gt ht0]
      ring
    exact Filter.Tendsto.congr' heq hcos
  have hRne : NeBot (𝓝[>] (0 : ℝ)) :=
    nhdsGT_neBot_of_exists_gt (a := (0 : ℝ)) ⟨1, by norm_num⟩
  have hd12 : d = 1 / 2 := tendsto_nhds_unique hRslope hRtarget
  have hLslope : Tendsto (fun t : ℝ => t⁻¹ • (f14 (0 + t) - f14 0))
      (𝓝[<] (0 : ℝ)) (𝓝 d) :=
    hderiv.tendsto_slope_zero_left
  have hLtarget : Tendsto (fun t : ℝ => t⁻¹ • (f14 (0 + t) - f14 0))
      (𝓝[<] (0 : ℝ)) (𝓝 (-Real.sin 1)) := by
    have hrec : Tendsto (fun t : ℝ => (t - 1)⁻¹) (𝓝[<] (0 : ℝ)) (𝓝 (-1)) := by
      have hlin : Tendsto (fun t : ℝ => t - 1) (𝓝[<] (0 : ℝ)) (𝓝 (-1)) := by
        have hid : Tendsto (fun t : ℝ => t) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
          have hc : ContinuousAt (fun t : ℝ => t) (0 : ℝ) := by
            have hci := continuous_id.continuousAt (x := (0 : ℝ))
            convert hci using 1
            funext x; rfl
          simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := (Set.Iio (0 : ℝ))))
        have hc1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 1) :=
          tendsto_const_nhds
        have h := hid.sub hc1
        simpa using h
      have h := hlin.inv₀ (by norm_num : (-1 : ℝ) ≠ 0)
      simpa using h
    have hsinlim : Tendsto (fun t : ℝ => Real.sin (1 / (t - 1))) (𝓝[<] (0 : ℝ))
        (𝓝 (-Real.sin 1)) := by
      have hrec' : Tendsto (fun t : ℝ => 1 / (t - 1)) (𝓝[<] (0 : ℝ)) (𝓝 (-1)) := by
        simpa [one_div] using hrec
      have h := (Real.continuous_sin.continuousAt (x := (-1 : ℝ))).tendsto.comp hrec'
      simpa [Function.comp_def, one_div, Real.sin_neg] using h
    have heq : (fun t : ℝ => Real.sin (1 / (t - 1))) =ᶠ[𝓝[<] (0 : ℝ)]
        fun t : ℝ => t⁻¹ • (f14 (0 + t) - f14 0) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t < 0 := Set.mem_Iio.mp ht
      have hnot : ¬ 0 < t := by linarith
      have hft : f14 (0 + t) = t * Real.sin (1 / (t - 1)) := by simp [f14, hnot]
      rw [hf0, hft, smul_eq_mul]
      field_simp [ne_of_lt ht0]
      ring
    exact Filter.Tendsto.congr' heq hsinlim
  have hLne : NeBot (𝓝[<] (0 : ℝ)) :=
    nhdsLT_neBot_of_exists_lt (a := (0 : ℝ)) ⟨-1, by norm_num⟩
  have hdneg : d = -Real.sin 1 := tendsto_nhds_unique hLslope hLtarget
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  linarith


end

end awesome_exams.ma117.midterm.y2022_fall.p1_4
