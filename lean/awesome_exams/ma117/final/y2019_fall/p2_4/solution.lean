module

public import awesome_exams.ma117.final.y2019_fall.p2_4.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p2_4

open Filter
open scoped Topology

public section

theorem p2_4 : p2_4_stmt := by
  have hAlim : Tendsto (fun x : ℝ => |x| * Real.log |x|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcomp : Continuous (fun x : ℝ => |x| * Real.log |x|) := by
      have h1 : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
      exact h1.comp continuous_abs
    have h0 : Tendsto (fun x : ℝ => |x| * Real.log |x|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have := (hcomp.continuousAt (x := (0 : ℝ))).tendsto
      simpa using this
    exact h0.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      |choice24 x| ≤ 2 * abs (|x| * Real.log |x|) := by
    have hnear : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), |x| < 1 / 2 := by
      have hmem : Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (|(0 : ℝ)|) := Iio_mem_nhds (by norm_num)
      have ht : Tendsto (fun x : ℝ => |x|) (𝓝 (0 : ℝ)) (𝓝 (|(0 : ℝ)|)) :=
        continuous_abs.continuousAt.tendsto
      exact eventually_nhdsWithin_of_eventually_nhds (ht.eventually hmem)
    filter_upwards [hnear, self_mem_nhdsWithin] with x hxlt hxne
    have hx0 : x ≠ 0 := hxne
    have hxle : x < 1 / 2 := (le_abs_self x).trans_lt hxlt
    have h1sub : 0 < 1 - x := by linarith
    have habsden : |x - 1| = 1 - x := by
      rw [abs_sub_comm, abs_of_pos h1sub]
    have hden_lb : (1 / 2 : ℝ) ≤ |x - 1| := by linarith
    have hdenpos : 0 < |x - 1| := by linarith
    have hinv : 1 / |x - 1| ≤ 2 := by
      rw [div_le_iff₀ hdenpos]
      linarith
    have hlog_nonneg : 0 ≤ abs (Real.log |x|) := abs_nonneg _
    have hsin_abs : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
    have hchoice_abs : |choice24 x| =
        abs (Real.log |x|) / |x - 1| * |Real.sin x| := by
      simp only [choice24]
      rw [abs_mul, abs_div, abs_abs]
    calc |choice24 x|
        = abs (Real.log |x|) / |x - 1| * |Real.sin x| := hchoice_abs
      _ = abs (Real.log |x|) * (1 / |x - 1|) * |Real.sin x| := by
          rw [div_eq_mul_inv]
          ring
      _ ≤ abs (Real.log |x|) * 2 * |x| := by
          gcongr
      _ = 2 * abs (|x| * Real.log |x|) := by
          rw [abs_mul, abs_of_nonneg (abs_nonneg x)]
          ring
  have habs_lim : Tendsto (fun x : ℝ => |choice24 x|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hg : Tendsto (fun x : ℝ => 2 * abs (|x| * Real.log |x|))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h := hAlim.abs.const_mul 2
      simpa using h
    exact squeeze_zero' (Eventually.of_forall fun x => abs_nonneg (choice24 x)) hbound hg
  have hlim0 : Tendsto choice24 (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using habs_lim
  have hloglim : Tendsto (fun x : ℝ => Real.log x / (x - 1)) (𝓝[≠] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hd : HasDerivAt Real.log (1 : ℝ) 1 := by
      have h := Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
      simpa using h
    have hs := hd.tendsto_slope
    refine hs.congr' ?_
    filter_upwards with x
    simp [slope_def_field]
  have hposNear1 : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), 0 < x :=
    eventually_nhdsWithin_of_eventually_nhds
      (show ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), (0 : ℝ) < x from Ioi_mem_nhds (by norm_num))
  have hposNear1' : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), 0 < x :=
    eventually_nhdsWithin_of_eventually_nhds
      (show ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), (0 : ℝ) < x from Ioi_mem_nhds (by norm_num))
  have hlim_left : Tendsto choice24 (𝓝[<] (1 : ℝ)) (𝓝 (-Real.sin 1)) := by
    have hlog_left : Tendsto (fun x : ℝ => Real.log x / (x - 1)) (𝓝[<] (1 : ℝ))
        (𝓝 (1 : ℝ)) :=
      hloglim.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
    have hsin_left : Tendsto Real.sin (𝓝[<] (1 : ℝ)) (𝓝 (Real.sin 1)) :=
      (Real.continuous_sin.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun x : ℝ => -(Real.log x / (x - 1)) * Real.sin x)
        (𝓝[<] (1 : ℝ)) (𝓝 (-Real.sin 1)) := by
      have h := hlog_left.neg.mul hsin_left
      simpa using h
    have heq : choice24 =ᶠ[𝓝[<] (1 : ℝ)]
        fun x : ℝ => -(Real.log x / (x - 1)) * Real.sin x := by
      filter_upwards [self_mem_nhdsWithin, hposNear1] with x hxlt hxgt
      have hx1 : x < 1 := hxlt
      have hsub : x - 1 < 0 := by linarith
      have habsden : |x - 1| = 1 - x := by
        rw [abs_of_neg hsub]
        ring
      have hrew : 1 - x = -(x - 1) := by ring
      simp only [choice24, habsden, hrew, div_neg, Real.log_abs]
    exact hprod.congr' heq.symm
  have hlim_right : Tendsto choice24 (𝓝[>] (1 : ℝ)) (𝓝 (Real.sin 1)) := by
    have hlog_right : Tendsto (fun x : ℝ => Real.log x / (x - 1)) (𝓝[>] (1 : ℝ))
        (𝓝 (1 : ℝ)) :=
      hloglim.mono_left (nhdsGT_le_nhdsNE (1 : ℝ))
    have hsin_right : Tendsto Real.sin (𝓝[>] (1 : ℝ)) (𝓝 (Real.sin 1)) :=
      (Real.continuous_sin.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun x : ℝ => (Real.log x / (x - 1)) * Real.sin x)
        (𝓝[>] (1 : ℝ)) (𝓝 (Real.sin 1)) := by
      have h := hlog_right.mul hsin_right
      simpa using h
    have heq : choice24 =ᶠ[𝓝[>] (1 : ℝ)]
        fun x : ℝ => (Real.log x / (x - 1)) * Real.sin x := by
      filter_upwards [self_mem_nhdsWithin, hposNear1'] with x hxgt hxpos
      have hx1 : 1 < x := hxgt
      have hsub : 0 < x - 1 := by linarith
      have habsden : |x - 1| = x - 1 := abs_of_pos hsub
      simp only [choice24, habsden, Real.log_abs]
    exact hprod.congr' heq.symm
  have hjump_ne : -Real.sin 1 ≠ Real.sin 1 := by
    have hsin_pos : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    linarith
  refine ⟨hlim0, hlim_left, hlim_right, hjump_ne, ?_⟩
  intro x hx0 hx1
  change ContinuousAt (fun y : ℝ => Real.log |y| / |y - 1| * Real.sin y) x
  have hlog : ContinuousAt (fun y : ℝ => Real.log |y|) x := by
    have h := Real.continuousAt_log (abs_ne_zero.mpr hx0)
    exact h.comp continuous_abs.continuousAt
  have hden : ContinuousAt (fun y : ℝ => |y - 1|) x := by
    have hcont : Continuous (fun y : ℝ => |y - 1|) := by fun_prop
    exact hcont.continuousAt
  have hsin : ContinuousAt (fun y : ℝ => Real.sin y) x := Real.continuous_sin.continuousAt
  exact (hlog.div hden (abs_ne_zero.mpr (sub_ne_zero.mpr hx1))).mul hsin

end

end awesome_exams.ma117.final.y2019_fall.p2_4
