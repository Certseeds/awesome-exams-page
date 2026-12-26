module

public import awesome_exams.ma117.final.y2018_fall.p14.statement
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p14

open MeasureTheory
open scoped Interval

public section

theorem p14_1 : p14_1_stmt := by
  intro x hx
  unfold F1
  have hu : 0 < x - 2 := by linarith
  have hlin : HasDerivAt (fun t : ℝ => t - 2) 1 x := by
    simpa using (hasDerivAt_id x).sub_const 2
  have hsqrt := hlin.sqrt (by linarith : x - 2 ≠ 0)
  have hterm1 := hsqrt.const_mul 2
  have hq : HasDerivAt (fun t : ℝ => (t - 2) / 3) (1 / 3) x := by
    simpa using hlin.div_const 3
  have hsqrt2 := hq.sqrt (by positivity : (x - 2) / 3 ≠ 0)
  have harctan0 := (Real.hasDerivAt_arctan (Real.sqrt ((x - 2) / 3))).comp x hsqrt2
  have harctan : HasDerivAt (fun t : ℝ => Real.arctan (Real.sqrt ((t - 2) / 3)))
      ((1 / (1 + (Real.sqrt ((x - 2) / 3)) ^ 2)) *
        ((1 / 3) / (2 * Real.sqrt ((x - 2) / 3)))) x := by
    simpa [Function.comp_def] using harctan0
  have hterm2 := harctan.const_mul (2 * Real.sqrt 3)
  have hsub := hterm1.sub hterm2
  convert hsub using 1
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsu : Real.sqrt (x - 2) ^ 2 = x - 2 := Real.sq_sqrt (le_of_lt hu)
  have hv : 0 < Real.sqrt (x - 2) := Real.sqrt_pos.mpr hu
  have hs3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hv_eq : Real.sqrt ((x - 2) / 3) = Real.sqrt (x - 2) / Real.sqrt 3 := by
    rw [Real.sqrt_div (le_of_lt hu) 3]
  rw [hv_eq]
  have hsqv : (Real.sqrt (x - 2) / Real.sqrt 3) ^ 2 = (x - 2) / 3 := by
    field_simp [hv.ne', hs3pos.ne']
    rw [hsu, hsq3]
  rw [hsqv]
  have hden1 : 1 + (x - 2) / 3 ≠ 0 := by positivity
  have hx1 : x + 1 ≠ 0 := by linarith
  field_simp [hden1, hv.ne', hs3pos.ne', hx1, hu.ne']
  rw [hsu, hsq3]
  ring

theorem p14_2 : p14_2_stmt := by
  intro x hcosne
  unfold F2
  have hcos : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
  have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have htan : HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := Real.hasDerivAt_tan hcosne
  have hterm1 := hid.mul htan
  have habs0 := hasDerivAt_abs hcosne
  have habscomp0 := habs0.comp x hcos
  have habscomp : HasDerivAt (fun t : ℝ => |Real.cos t|)
      ((SignType.sign (Real.cos x) : ℝ) * (-Real.sin x)) x := by
    simpa [Function.comp_def] using habscomp0
  have habsne : |Real.cos x| ≠ 0 := abs_ne_zero.mpr hcosne
  have hterm2 := habscomp.log habsne
  have hx2 := (hasDerivAt_pow 2 x).div_const 2
  have hterm3 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
    have h := hx2.neg
    convert h using 1
    ring
  have hsum0 := (hterm1.add hterm2).add hterm3
  convert hsum0 using 1
  have hlog_deriv : (SignType.sign (Real.cos x) : ℝ) * (-Real.sin x) / |Real.cos x| =
      -Real.tan x := by
    rcases lt_or_gt_of_ne hcosne with hneg | hpos
    · have hs : (SignType.sign (Real.cos x) : ℝ) = -1 := by
        rw [sign_neg hneg, SignType.coe_neg, SignType.coe_one]
      rw [hs, abs_of_neg hneg]
      ring_nf
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcosne]
    · have hs : (SignType.sign (Real.cos x) : ℝ) = 1 := by
        rw [sign_pos hpos, SignType.coe_one]
      rw [hs, abs_of_pos hpos]
      ring_nf
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcosne]
  have htan2 : (1 / Real.cos x ^ 2) - 1 = (Real.tan x) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have hs := Real.sin_sq_add_cos_sq x
    field_simp [hcosne]
    nlinarith [hs]
  rw [hlog_deriv]
  have h1 : 1 * Real.tan x + x * (1 / Real.cos x ^ 2) + -Real.tan x + -x
      = x * ((1 / Real.cos x ^ 2) - 1) := by ring
  rw [h1, htan2]

private noncomputable def G143 (x : ℝ) : ℝ :=
  (1 / 2) * Real.arctan (Real.sqrt (x ^ 4 - 1))

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
  simpa [Real.sqrt_one] using h

private lemma hasDerivAt_G143 (x : ℝ) (hx : 1 < x) :
    HasDerivAt G143 (1 / (x * Real.sqrt (x ^ 4 - 1))) x := by
  unfold G143
  have hxpos : 0 < x := by linarith
  have hx2 : 1 < x ^ 2 := by nlinarith [hx]
  have hx4 : 1 < x ^ 4 := by
    calc (1 : ℝ) < x ^ 2 := hx2
      _ < (x ^ 2) ^ 2 := by nlinarith [hx2]
      _ = x ^ 4 := by ring
  have h4pos : 0 < x ^ 4 - 1 := by linarith
  have hp0 := (hasDerivAt_pow 4 x).add_const (-1)
  have hp : HasDerivAt (fun t : ℝ => t ^ 4 - 1) (4 * x ^ 3) x := by
    convert hp0 using 1
  have hsqrt := hp.sqrt h4pos.ne'
  have harctan0 := (Real.hasDerivAt_arctan (Real.sqrt (x ^ 4 - 1))).comp x hsqrt
  have harctan_fun : (Real.arctan ∘ fun y => Real.sqrt (y ^ 4 - 1)) =
      fun t : ℝ => Real.arctan (Real.sqrt (t ^ 4 - 1)) := by
    funext t
    rfl
  have harctan : HasDerivAt (fun t : ℝ => Real.arctan (Real.sqrt (t ^ 4 - 1)))
      ((1 / (1 + (Real.sqrt (x ^ 4 - 1)) ^ 2)) *
        (4 * x ^ 3 / (2 * Real.sqrt (x ^ 4 - 1)))) x := by
    rw [harctan_fun] at harctan0
    exact harctan0
  have hhalf := harctan.const_mul (1 / 2)
  convert hhalf using 1
  have hsq : Real.sqrt (x ^ 4 - 1) ^ 2 = x ^ 4 - 1 := Real.sq_sqrt (le_of_lt h4pos)
  have hsqrtpos : 0 < Real.sqrt (x ^ 4 - 1) := Real.sqrt_pos.mpr h4pos
  rw [hsq]
  field_simp [hxpos.ne', hsqrtpos.ne']
  ring

private lemma G143_continuousOn :
    ContinuousOn G143 (Set.Icc (1 : ℝ) (Real.sqrt 2)) := by
  unfold G143
  fun_prop

private lemma integrand_f_integrable :
    IntervalIntegrable (fun x : ℝ => 1 / (x * Real.sqrt (x ^ 4 - 1)))
      volume (1 : ℝ) (Real.sqrt 2) := by
  have hle : (1 : ℝ) ≤ Real.sqrt 2 := le_of_lt one_lt_sqrt_two
  have hcont_f_Ioc : ContinuousOn (fun x : ℝ => 1 / (x * Real.sqrt (x ^ 4 - 1)))
      (Set.Ioc (1 : ℝ) (Real.sqrt 2)) := by
    intro x hx
    have hx1 : 1 < x := hx.1
    have hxpos : 0 < x := by linarith
    have hx2 : 1 < x ^ 2 := by nlinarith [hx1]
    have hx4 : 1 < x ^ 4 := by
      calc (1 : ℝ) < x ^ 2 := hx2
        _ < (x ^ 2) ^ 2 := by nlinarith [hx2]
        _ = x ^ 4 := by ring
    have hx4pos : 0 < x ^ 4 - 1 := by linarith
    have hsqrtpos : 0 < Real.sqrt (x ^ 4 - 1) := Real.sqrt_pos.mpr hx4pos
    have hpoly : ContinuousAt (fun t : ℝ => t ^ 4 - 1) x := by fun_prop
    have hsqcont : ContinuousAt (fun t : ℝ => Real.sqrt (t ^ 4 - 1)) x := hpoly.sqrt
    have hdencont : ContinuousAt (fun t : ℝ => t * Real.sqrt (t ^ 4 - 1)) x :=
      continuousAt_id.mul hsqcont
    have hdenne : x * Real.sqrt (x ^ 4 - 1) ≠ 0 :=
      mul_ne_zero hxpos.ne' hsqrtpos.ne'
    exact (continuousAt_const.div hdencont hdenne).continuousWithinAt
  have hbase : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ)))
      volume (0 : ℝ) (Real.sqrt 2 - 1) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hdom : IntervalIntegrable (fun x : ℝ => (x - 1) ^ (-(1 / 2 : ℝ)))
      volume (1 : ℝ) (Real.sqrt 2) := by
    have h := hbase.comp_sub_right 1 (by finiteness)
    simpa using h
  have hdom_int : IntegrableOn (fun x : ℝ => (x - 1) ^ (-(1 / 2 : ℝ)))
      (Set.Ioc (1 : ℝ) (Real.sqrt 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hdom
  have hmeas : AEStronglyMeasurable (fun x : ℝ => 1 / (x * Real.sqrt (x ^ 4 - 1)))
      (volume.restrict (Set.Ioc (1 : ℝ) (Real.sqrt 2))) :=
    hcont_f_Ioc.aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ x ∈ Set.Ioc (1 : ℝ) (Real.sqrt 2),
      ‖1 / (x * Real.sqrt (x ^ 4 - 1))‖ ≤ (x - 1) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have hx1 : 1 < x := hx.1
    have hxge : 1 ≤ x := le_of_lt hx1
    have hxpos : 0 < x := by linarith
    have hx2 : 1 < x ^ 2 := by nlinarith [hx1]
    have hx4 : 1 < x ^ 4 := by
      calc (1 : ℝ) < x ^ 2 := hx2
        _ < (x ^ 2) ^ 2 := by nlinarith [hx2]
        _ = x ^ 4 := by ring
    have hx4pos : 0 < x ^ 4 - 1 := by linarith
    have hsqrtpos : 0 < Real.sqrt (x ^ 4 - 1) := Real.sqrt_pos.mpr hx4pos
    have hfnonneg : 0 ≤ 1 / (x * Real.sqrt (x ^ 4 - 1)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hfnonneg]
    have hle4 : 4 * (x - 1) ≤ x ^ 4 - 1 := by
      have hfac : x ^ 4 - 1 - 4 * (x - 1) = (x - 1) ^ 2 * (x ^ 2 + 2 * x + 3) := by ring
      have hqpos : 0 ≤ (x - 1) ^ 2 * (x ^ 2 + 2 * x + 3) := by
        have h1 : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ x ^ 2 + 2 * x + 3 := by nlinarith [sq_nonneg (x + 1), hx1]
        exact mul_nonneg h1 h2
      linarith
    have hsqrtge : 2 * Real.sqrt (x - 1) ≤ Real.sqrt (x ^ 4 - 1) := by
      have hs := Real.sqrt_le_sqrt hle4
      have hmul : Real.sqrt (4 * (x - 1)) = Real.sqrt 4 * Real.sqrt (x - 1) :=
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (x - 1)
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
        norm_num
      rw [hmul, hsqrt4] at hs
      exact hs
    have hsxpos : 0 < Real.sqrt (x - 1) := Real.sqrt_pos.mpr (by linarith)
    have hden1 : 0 < 2 * Real.sqrt (x - 1) := by positivity
    have hstep1 : 1 / (x * Real.sqrt (x ^ 4 - 1)) ≤ 1 / (2 * Real.sqrt (x - 1)) := by
      apply one_div_le_one_div_of_le hden1
      have hm1 : x * (2 * Real.sqrt (x - 1)) ≤ x * Real.sqrt (x ^ 4 - 1) :=
        mul_le_mul_of_nonneg_left hsqrtge (le_of_lt hxpos)
      have hm2 : 2 * Real.sqrt (x - 1) ≤ x * (2 * Real.sqrt (x - 1)) := by
        have := mul_le_mul_of_nonneg_right hxge (le_of_lt hden1)
        simpa using this
      linarith
    have hstep2 : 1 / (2 * Real.sqrt (x - 1)) ≤ 1 / Real.sqrt (x - 1) := by
      apply one_div_le_one_div_of_le hsxpos
      nlinarith [hsxpos]
    have hdom_eq : (x - 1) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (x - 1) := by
      rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ x - 1), Real.sqrt_eq_rpow]
      rw [inv_eq_one_div]
    linarith
  have hint_Ioc : IntegrableOn (fun x : ℝ => 1 / (x * Real.sqrt (x ^ 4 - 1)))
      (Set.Ioc (1 : ℝ) (Real.sqrt 2)) volume := by
    refine MeasureTheory.Integrable.mono' hdom_int hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hbound x hx
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hint_Ioc

theorem p14_3 : p14_3_stmt := by
  have hle : (1 : ℝ) ≤ Real.sqrt 2 := le_of_lt one_lt_sqrt_two
  have hderiv : ∀ x ∈ Set.Ioo (1 : ℝ) (Real.sqrt 2),
      HasDerivAt G143 (1 / (x * Real.sqrt (x ^ 4 - 1))) x :=
    fun x hx => hasDerivAt_G143 x hx.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    G143_continuousOn hderiv integrand_f_integrable
  have hGsqrt2 : G143 (Real.sqrt 2) = Real.pi / 6 := by
    unfold G143
    have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpow : (Real.sqrt 2) ^ 4 - 1 = 3 := by
      calc (Real.sqrt 2) ^ 4 - 1 = ((Real.sqrt 2) ^ 2) ^ 2 - 1 := by ring
        _ = 3 := by rw [hs]; norm_num
    rw [hpow, Real.arctan_sqrt_three]
    ring
  have hG1 : G143 1 = 0 := by
    unfold G143
    have hpow : (1 : ℝ) ^ 4 - 1 = 0 := by norm_num
    rw [hpow]
    simp
  change ∫ x in (1 : ℝ)..(Real.sqrt 2), 1 / (x * Real.sqrt (x ^ 4 - 1)) = Real.pi / 6
  rw [hFTC, hGsqrt2, hG1]
  norm_num

theorem p14_4 : p14_4_stmt := by
  intro x
  unfold F4
  have hsin : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
  have hcos : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
  have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h1 := hid.mul hsin
  have h2 := hcos.const_mul (2 / 3 : ℝ)
  have hcos3 := hcos.pow 3
  have h3 := hcos3.const_mul (1 / 9 : ℝ)
  have hsin3 := hsin.pow 3
  have h4 := (hid.mul hsin3).const_mul (-(1 / 3 : ℝ))
  have hsum0 := (h1.add h2).add (h3.add h4)
  convert hsum0 using 1
  · ext t
    simp [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · norm_num
    have hs : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    have hcos2 : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [hs]
    have hcos3 : Real.cos x ^ 3 = Real.cos x * (1 - Real.sin x ^ 2) := by
      calc Real.cos x ^ 3 = Real.cos x * Real.cos x ^ 2 := by ring
        _ = Real.cos x * (1 - Real.sin x ^ 2) := by rw [hcos2]
    have hsin3' : Real.sin x ^ 3 = Real.sin x * (1 - Real.cos x ^ 2) := by
      calc Real.sin x ^ 3 = Real.sin x * Real.sin x ^ 2 := by ring
        _ = Real.sin x * (1 - Real.cos x ^ 2) := by
          have : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [hs]
          rw [this]
    rw [hcos3, hsin3']
    ring

theorem p14 : p14_stmt := ⟨p14_1, p14_2, p14_3, p14_4⟩

end

end awesome_exams.ma117.final.y2018_fall.p14
