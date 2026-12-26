module

public import awesome_exams.ma203a.final.y2022_fall_b.p6.statement

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma203a.final.y2022_fall_b.p6

open MeasureTheory Filter
open scoped Topology Interval

@[expose] public section

private lemma log_continuousOn_uIcc : ContinuousOn Real.log (Set.uIcc (1 : ℝ) 2) := by
  refine ContinuousOn.log continuousOn_id (fun x hx => ?_)
  rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
  linarith [hx.1]

private lemma log_sq_cos_intervalIntegrable (n : ℕ) :
    IntervalIntegrable (fun x : ℝ => Real.log x * (Real.cos ((n : ℝ) * x)) ^ 2)
      volume 1 2 := by
  apply ContinuousOn.intervalIntegrable
  exact log_continuousOn_uIcc.mul
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).continuousOn

private lemma log_intervalIntegrable : IntervalIntegrable Real.log volume (1 : ℝ) 2 :=
  log_continuousOn_uIcc.intervalIntegrable

private lemma log_cos_intervalIntegrable {a : ℝ} :
    IntervalIntegrable (fun x : ℝ => Real.log x * Real.cos (a * x)) volume 1 2 := by
  apply ContinuousOn.intervalIntegrable
  exact log_continuousOn_uIcc.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn

private lemma integral_log_eq : ∫ x in (1 : ℝ)..2, Real.log x = 2 * Real.log 2 - 1 := by
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun x : ℝ => x * Real.log x - x) (Real.log x) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log x - x)
        (1 * Real.log x + x * x⁻¹ - 1) x := by
      have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)).sub (hasDerivAt_id x)
      rw [Pi.mul_def, Pi.sub_def] at h
      simpa only [id_eq, one_mul] using h
    convert h1 using 1
    rw [one_mul, mul_inv_cancel₀ hx0]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv log_intervalIntegrable
  rw [h]
  norm_num [Real.log_one]
  ring

private lemma I_decomp {n : ℕ} (hn : 1 ≤ n) :
    I n = (Real.log 2 - 1 / 2) +
      (1 / 2) * ((Real.log 2 * Real.sin (4 * (n : ℝ))) / (2 * (n : ℝ)) -
        (1 / (2 * (n : ℝ))) * ∫ x in (1 : ℝ)..2, Real.sin (2 * (n : ℝ) * x) / x) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n : (2 : ℝ) * (n : ℝ) ≠ 0 := by positivity
  have hfun : (fun x : ℝ => Real.log x * (Real.cos ((n : ℝ) * x)) ^ 2) =
      (fun x : ℝ => (1 / 2) * Real.log x +
        (1 / 2) * (Real.log x * Real.cos (2 * (n : ℝ) * x))) := by
    funext x
    have hc : (Real.cos ((n : ℝ) * x)) ^ 2 =
        (1 + Real.cos (2 * (n : ℝ) * x)) / 2 := by
      rw [show 2 * (n : ℝ) * x = 2 * ((n : ℝ) * x) by ring, Real.cos_two_mul]
      ring
    rw [hc]
    ring
  have hlogcos : IntervalIntegrable
      (fun x : ℝ => Real.log x * Real.cos (2 * (n : ℝ) * x)) volume 1 2 :=
    log_cos_intervalIntegrable
  unfold I
  rw [hfun, intervalIntegral.integral_add (log_intervalIntegrable.const_mul (1 / 2))
    (hlogcos.const_mul (1 / 2)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_log_eq]
  have hv : ∀ x ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun x : ℝ => Real.sin (2 * (n : ℝ) * x) / (2 * (n : ℝ)))
        (Real.cos (2 * (n : ℝ) * x)) x := by
    intro x _
    have h : HasDerivAt (fun x : ℝ => Real.sin (2 * (n : ℝ) * x) / (2 * (n : ℝ)))
        (Real.cos (2 * (n : ℝ) * x) * (2 * (n : ℝ)) / (2 * (n : ℝ))) x := by
      simpa using ((Real.hasDerivAt_sin (2 * (n : ℝ) * x)).comp x
        ((hasDerivAt_id x).const_mul (2 * (n : ℝ)))).div_const (2 * (n : ℝ))
    convert h using 1
    field_simp
  have hu : ∀ x ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt Real.log (x⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    exact Real.hasDerivAt_log (by linarith [hx.1])
  have hu' : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    change x ≠ 0
    linarith [hx.1]
  have hv' : IntervalIntegrable (fun x : ℝ => Real.cos (2 * (n : ℝ) * x)) volume 1 2 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hcont_u : ContinuousOn Real.log (Set.uIcc (1 : ℝ) 2) := log_continuousOn_uIcc
  have hcont_v : ContinuousOn (fun x : ℝ => Real.sin (2 * (n : ℝ) * x) / (2 * (n : ℝ)))
      (Set.uIcc (1 : ℝ) 2) := by
    apply Continuous.continuousOn
    fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hcont_u hcont_v
    (fun x hx => hu x
      (Set.Ioo_subset_Icc_self (by simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hx)))
    (fun x hx => hv x
      (Set.Ioo_subset_Icc_self (by simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hx)))
    hu' hv'
  have hpoint : (fun x : ℝ => x⁻¹ * (Real.sin (2 * (n : ℝ) * x) / (2 * (n : ℝ)))) =
      (fun x : ℝ => (1 / (2 * (n : ℝ))) * (Real.sin (2 * (n : ℝ) * x) / x)) := by
    funext x
    simp only [div_eq_mul_inv, one_mul]
    ring
  rw [hpoint, intervalIntegral.integral_const_mul] at hibp
  rw [hibp]
  norm_num [Real.log_one]
  rw [show 2 * (n : ℝ) * 2 = 4 * (n : ℝ) by ring]
  ring

private lemma log_two_bound : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  refine ⟨Real.log_nonneg (by norm_num), ?_⟩
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
  linarith

private lemma remainder_bound {n : ℕ} (hn : 1 ≤ n) :
    ‖I n - (Real.log 2 - 1 / 2)‖ ≤ 1 / (2 * (n : ℝ)) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2npos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  rw [I_decomp hn]
  have hsub : (Real.log 2 - 1 / 2) +
      (1 / 2) * ((Real.log 2 * Real.sin (4 * (n : ℝ))) / (2 * (n : ℝ)) -
        (1 / (2 * (n : ℝ))) * ∫ x in (1 : ℝ)..2, Real.sin (2 * (n : ℝ) * x) / x) -
      (Real.log 2 - 1 / 2) =
      (1 / 2) * ((Real.log 2 * Real.sin (4 * (n : ℝ))) / (2 * (n : ℝ)) -
        (1 / (2 * (n : ℝ))) * ∫ x in (1 : ℝ)..2, Real.sin (2 * (n : ℝ) * x) / x) := by ring
  rw [hsub]
  have hint_bound : |∫ x in (1 : ℝ)..2, Real.sin (2 * (n : ℝ) * x) / x| ≤ 1 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (1 : ℝ)) (b := (2 : ℝ)) (C := (1 : ℝ))
      (f := fun x : ℝ => Real.sin (2 * (n : ℝ) * x) / x) ?_
    · convert h using 1
      norm_num
    · intro x hx
      rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hx.1] : (0 : ℝ) < x)]
      have hx1 : (1 : ℝ) ≤ x := le_of_lt hx.1
      have hs := Real.abs_sin_le_one (2 * (n : ℝ) * x)
      have habs : |Real.sin (2 * (n : ℝ) * x)| ≤ 1 := hs
      calc |Real.sin (2 * (n : ℝ) * x)| / x ≤ 1 / x := by
            apply div_le_div_of_nonneg_right habs (by linarith)
        _ ≤ 1 / 1 := by
            apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx1
        _ = 1 := by norm_num
  have hsin1 : |Real.sin (4 * (n : ℝ))| ≤ 1 := Real.abs_sin_le_one _
  have hlog2 := log_two_bound
  have habs_eq : ‖(1 / 2 : ℝ) * ((Real.log 2 * Real.sin (4 * (n : ℝ))) / (2 * (n : ℝ)) -
      (1 / (2 * (n : ℝ))) * ∫ x in (1 : ℝ)..2, Real.sin (2 * (n : ℝ) * x) / x)‖ =
      (1 / 2) * |(Real.log 2 * Real.sin (4 * (n : ℝ))) / (2 * (n : ℝ)) -
        (1 / (2 * (n : ℝ))) * ∫ x in (1 : ℝ)..2, Real.sin (2 * (n : ℝ) * x) / x| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [habs_eq]
  have ht1 :
      |(Real.log 2 * Real.sin (4 * (n : ℝ))) / (2 * (n : ℝ))| ≤ Real.log 2 / (2 * (n : ℝ)) := by
    rw [abs_div, abs_mul, abs_of_nonneg hlog2.1, abs_of_pos h2npos]
    apply div_le_div_of_nonneg_right _ h2npos.le
    calc Real.log 2 * |Real.sin (4 * (n : ℝ))| ≤ Real.log 2 * 1 :=
          mul_le_mul_of_nonneg_left hsin1 hlog2.1
      _ = Real.log 2 := mul_one _
  have ht2 : |(1 / (2 * (n : ℝ))) * ∫ x in (1 : ℝ)..2, Real.sin (2 * (n : ℝ) * x) / x| ≤
      1 / (2 * (n : ℝ)) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ)))]
    calc (1 / (2 * (n : ℝ))) * |∫ x in (1 : ℝ)..2, Real.sin (2 * (n : ℝ) * x) / x|
        ≤ (1 / (2 * (n : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hint_bound (by positivity)
      _ = 1 / (2 * (n : ℝ)) := mul_one _
  have hsum : |(Real.log 2 * Real.sin (4 * (n : ℝ))) / (2 * (n : ℝ)) -
      (1 / (2 * (n : ℝ))) * ∫ x in (1 : ℝ)..2, Real.sin (2 * (n : ℝ) * x) / x| ≤
      Real.log 2 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) :=
    (abs_sub _ _).trans (add_le_add ht1 ht2)
  have hfinal : (1 / 2 : ℝ) * (Real.log 2 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ))) ≤
      1 / (2 * (n : ℝ)) := by
    have hl2 : Real.log 2 / (2 * (n : ℝ)) ≤ 1 / (2 * (n : ℝ)) := by
      apply div_le_div_of_nonneg_right hlog2.2 h2npos.le
    linarith
  linarith [le_trans (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)) hfinal]

theorem p6 : p6_stmt := by
  change Filter.Tendsto I Filter.atTop (nhds (Real.log 2 - 1 / 2))
  rw [tendsto_iff_dist_tendsto_zero]
  have hbound : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ))) Filter.atTop (nhds 0) := by
    have htop : Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop htop
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => dist_nonneg) ?_
    hbound
  exact Filter.eventually_atTop.2 ⟨1, fun n hn => by
    rw [Real.dist_eq]
    exact remainder_bound hn⟩

end

end awesome_exams.ma203a.final.y2022_fall_b.p6
