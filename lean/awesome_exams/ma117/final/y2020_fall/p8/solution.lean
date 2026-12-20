module

public import awesome_exams.ma117.final.y2020_fall.p8.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p8

open MeasureTheory Filter
open scoped Topology

public section

private lemma hasDerivAt_F81 (x : ℝ) (hx : x ∈ Set.Icc (Real.pi / 6) (Real.pi / 3)) :
    HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * (-Real.cos y / (Real.sin y) ^ 2 +
        Real.log ((1 - Real.cos y) / Real.sin y)))
      (1 / (Real.sin x) ^ 3) x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinpos : 0 < Real.sin x := by
    apply Real.sin_pos_of_mem_Ioo
    constructor <;> linarith [hx.1, hx.2, hpi]
  have hcoslt1 : Real.cos x < 1 := by
    have hs2 := Real.sin_sq_add_cos_sq x
    have hsin2pos : 0 < Real.sin x ^ 2 := sq_pos_of_pos hsinpos
    by_contra h
    have h1 : 1 ≤ Real.cos x := le_of_not_gt h
    have hc2 : 1 ≤ Real.cos x ^ 2 := by nlinarith
    nlinarith
  have hsinne : Real.sin x ≠ 0 := hsinpos.ne'
  have hsin2ne : (Real.sin x) ^ 2 ≠ 0 := pow_ne_zero 2 hsinne
  have hRpos : 0 < (1 - Real.cos x) / Real.sin x := div_pos (by linarith) hsinpos
  have hsin : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
  have hcos : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
  have hsin2 : HasDerivAt (fun y : ℝ => (Real.sin y) ^ 2)
      (2 * Real.sin x * Real.cos x) x := by
    have h := (hasDerivAt_pow 2 (Real.sin x)).comp x hsin
    convert h using 1
    · ext y; rfl
    · ring
  have hnum : HasDerivAt (fun y : ℝ => -Real.cos y) (Real.sin x) x := by
    simpa using hcos.fun_neg
  have hquot : HasDerivAt (fun y : ℝ => -Real.cos y / (Real.sin y) ^ 2)
      ((Real.sin x * (Real.sin x) ^ 2 - (-Real.cos x) * (2 * Real.sin x * Real.cos x)) /
        ((Real.sin x) ^ 2) ^ 2) x :=
    hnum.fun_div hsin2 hsin2ne
  have hone : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x :=
    hasDerivAt_const (x := x) (c := (1 : ℝ))
  have hnum1 : HasDerivAt (fun y : ℝ => 1 - Real.cos y) (Real.sin x) x := by
    simpa using hone.fun_sub hcos
  have hR : HasDerivAt (fun y : ℝ => (1 - Real.cos y) / Real.sin y)
      ((Real.sin x * Real.sin x - (1 - Real.cos x) * Real.cos x) /
        (Real.sin x) ^ 2) x :=
    hnum1.fun_div hsin hsinne
  have hlogR : HasDerivAt (fun y : ℝ => Real.log ((1 - Real.cos y) / Real.sin y))
      (((Real.sin x * Real.sin x - (1 - Real.cos x) * Real.cos x) /
        (Real.sin x) ^ 2) / ((1 - Real.cos x) / Real.sin x)) x :=
    hR.log hRpos.ne'
  have hsum : HasDerivAt (fun y : ℝ => -Real.cos y / (Real.sin y) ^ 2 +
        Real.log ((1 - Real.cos y) / Real.sin y))
      ((Real.sin x * (Real.sin x) ^ 2 - (-Real.cos x) * (2 * Real.sin x * Real.cos x)) /
        ((Real.sin x) ^ 2) ^ 2 +
        (((Real.sin x * Real.sin x - (1 - Real.cos x) * Real.cos x) /
          (Real.sin x) ^ 2) / ((1 - Real.cos x) / Real.sin x))) x := by
    exact hquot.fun_add hlogR
  have hF : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * (-Real.cos y / (Real.sin y) ^ 2 +
        Real.log ((1 - Real.cos y) / Real.sin y)))
      ((1 / 2 : ℝ) *
        ((Real.sin x * (Real.sin x) ^ 2 - (-Real.cos x) * (2 * Real.sin x * Real.cos x)) /
          ((Real.sin x) ^ 2) ^ 2 +
          (((Real.sin x * Real.sin x - (1 - Real.cos x) * Real.cos x) /
            (Real.sin x) ^ 2) / ((1 - Real.cos x) / Real.sin x)))) x := by
    exact hsum.const_mul (1 / 2 : ℝ)
  refine hF.congr_deriv ?_
  have hs2 := Real.sin_sq_add_cos_sq x
  field_simp [hsinne, hsin2ne, hRpos.ne']
  nlinarith [hs2]

theorem p8_1 : p8_1_stmt := by
  unfold p8_1_stmt
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle : Real.pi / 6 ≤ Real.pi / 3 := by linarith
  have hcont : ContinuousOn (fun x : ℝ => 1 / (Real.sin x) ^ 3)
      (Set.uIcc (Real.pi / 6) (Real.pi / 3)) := by
    rw [Set.uIcc_of_le hle]
    have hsincont : ContinuousOn Real.sin (Set.Icc (Real.pi / 6) (Real.pi / 3)) :=
      Real.continuous_sin.continuousOn
    refine continuousOn_const.div (hsincont.pow 3) ?_
    intro x hx
    exact pow_ne_zero 3 (Real.sin_pos_of_mem_Ioo ⟨by linarith [hx.1, hpi],
      by linarith [hx.2, hpi]⟩).ne'
  have hint : IntervalIntegrable (fun x : ℝ => 1 / (Real.sin x) ^ 3)
      volume (Real.pi / 6) (Real.pi / 3) :=
    hcont.intervalIntegrable (μ := volume)
  have hF : ∀ x ∈ Set.uIcc (Real.pi / 6) (Real.pi / 3),
      HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * (-Real.cos y / (Real.sin y) ^ 2 +
        Real.log ((1 - Real.cos y) / Real.sin y)))
      (integrand8_1 x) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    exact hasDerivAt_F81 x hx
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [hInt]
  rw [Real.cos_pi_div_six, Real.sin_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hlogv : Real.log ((1 - 1 / 2) / (Real.sqrt 3 / 2)) = -(1 / 2) * Real.log 3 := by
    have hval : (1 - 1 / 2) / (Real.sqrt 3 / 2) = (Real.sqrt 3)⁻¹ := by
      field_simp
      norm_num
    rw [hval, Real.log_inv, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have hval6 : (1 / 2 : ℝ) * (-(Real.sqrt 3 / 2) / (1 / 2) ^ 2 +
      Real.log ((1 - Real.sqrt 3 / 2) / (1 / 2))) =
      -Real.sqrt 3 + (1 / 2 : ℝ) * Real.log (2 - Real.sqrt 3) := by
    have harg : (1 - Real.sqrt 3 / 2) / (1 / 2) = 2 - Real.sqrt 3 := by
      field_simp
    rw [harg]
    field_simp
  have hval3 : (1 / 2 : ℝ) * (-(1 / 2) / (Real.sqrt 3 / 2) ^ 2 +
      Real.log ((1 - 1 / 2) / (Real.sqrt 3 / 2))) =
      -(1 / 3 : ℝ) - (1 / 4 : ℝ) * Real.log 3 := by
    rw [hlogv]
    have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [hsq]
    field_simp
    ring
  rw [hval3, hval6]
  ring

private lemma hasDerivAt_anti (x : ℝ) (hx : 2 < x) :
    HasDerivAt (fun y : ℝ => Real.sqrt (y - 2) * Real.sqrt y +
        2 * Real.log (Real.sqrt (y - 2) + Real.sqrt y))
      (Real.sqrt (x / (x - 2))) x := by
  have hx0 : 0 < x := by linarith
  have hlin : HasDerivAt (fun y : ℝ => y - 2) 1 x := by
    simpa using (hasDerivAt_id x).sub_const 2
  have h1 : HasDerivAt (fun y : ℝ => Real.sqrt (y - 2)) (1 / (2 * Real.sqrt (x - 2))) x :=
    hlin.sqrt (by linarith : x - 2 ≠ 0)
  have h2 : HasDerivAt (fun y : ℝ => Real.sqrt y) (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt hx0.ne'
  have hprod : HasDerivAt (fun y : ℝ => Real.sqrt (y - 2) * Real.sqrt y)
      ((1 / (2 * Real.sqrt (x - 2))) * Real.sqrt x +
        Real.sqrt (x - 2) * (1 / (2 * Real.sqrt x))) x := by
    simpa using h1.fun_mul h2
  have hsum : HasDerivAt (fun y : ℝ => Real.sqrt (y - 2) + Real.sqrt y)
      (1 / (2 * Real.sqrt (x - 2)) + 1 / (2 * Real.sqrt x)) x := by
    simpa using h1.fun_add h2
  have hA : 0 < Real.sqrt (x - 2) := Real.sqrt_pos.mpr (by linarith)
  have hB : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsumpos : 0 < Real.sqrt (x - 2) + Real.sqrt x := add_pos hA hB
  have hlog : HasDerivAt (fun y : ℝ => Real.log (Real.sqrt (y - 2) + Real.sqrt y))
      ((1 / (2 * Real.sqrt (x - 2)) + 1 / (2 * Real.sqrt x)) /
        (Real.sqrt (x - 2) + Real.sqrt x)) x :=
    hsum.log hsumpos.ne'
  have h2log : HasDerivAt (fun y : ℝ => 2 * Real.log (Real.sqrt (y - 2) + Real.sqrt y))
      (2 * ((1 / (2 * Real.sqrt (x - 2)) + 1 / (2 * Real.sqrt x)) /
        (Real.sqrt (x - 2) + Real.sqrt x))) x := by
    simpa using hlog.const_mul 2
  have h := hprod.fun_add h2log
  refine h.congr_deriv ?_
  have hA2 : Real.sqrt (x - 2) ^ 2 = x - 2 := Real.sq_sqrt (by linarith)
  have hB2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  rw [Real.sqrt_div (le_of_lt hx0)]
  have hD : (1 / (2 * Real.sqrt (x - 2))) * Real.sqrt x +
        Real.sqrt (x - 2) * (1 / (2 * Real.sqrt x)) +
        2 * ((1 / (2 * Real.sqrt (x - 2)) + 1 / (2 * Real.sqrt x)) /
          (Real.sqrt (x - 2) + Real.sqrt x)) =
        Real.sqrt x / Real.sqrt (x - 2) := by
    field_simp [hA.ne', hB.ne', hsumpos.ne']
    nlinarith [hA2, hB2]
  exact hD

theorem p8_2 : p8_2_stmt := by
  intro x hx
  have h := hasDerivAt_anti x hx
  have hfun : antideriv8_2 = fun y : ℝ => Real.sqrt (y - 2) * Real.sqrt y +
      2 * Real.log (Real.sqrt (y - 2) + Real.sqrt y) := by
    funext y
    unfold antideriv8_2
    rfl
  rw [hfun]
  exact h.deriv

private lemma hasDerivAt_F83 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => y * ((Real.log y) ^ 3 - 3 * (Real.log y) ^ 2 +
        6 * Real.log y - 6)) ((Real.log x) ^ 3) x := by
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * (Real.log x) ^ 2) (Real.log x) := by
    simpa using hasDerivAt_pow 3 (Real.log x)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * Real.log x) (Real.log x) := by
    simpa using hasDerivAt_pow 2 (Real.log x)
  have h1 : HasDerivAt (fun t : ℝ => t) 1 (Real.log x) := hasDerivAt_id' (Real.log x)
  have h0 : HasDerivAt (fun _ : ℝ => (6 : ℝ)) 0 (Real.log x) :=
    hasDerivAt_const (x := Real.log x) (c := (6 : ℝ))
  have hq : HasDerivAt (fun t : ℝ => t ^ 3 - 3 * t ^ 2 + 6 * t - 6)
      (3 * (Real.log x) ^ 2 - 3 * (2 * Real.log x) + 6 * 1 - 0) (Real.log x) := by
    exact h3.fun_sub (h2.const_mul 3) |>.fun_add (h1.const_mul 6) |>.fun_sub h0
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx
  have hcomp : HasDerivAt (fun y : ℝ => (Real.log y) ^ 3 - 3 * (Real.log y) ^ 2 +
        6 * Real.log y - 6)
      ((3 * (Real.log x) ^ 2 - 3 * (2 * Real.log x) + 6 * 1 - 0) * x⁻¹) x := by
    have h := hq.comp x hlog
    convert h using 1
    ext y; rfl
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
  have hF : HasDerivAt (fun y : ℝ => y * ((Real.log y) ^ 3 - 3 * (Real.log y) ^ 2 +
        6 * Real.log y - 6))
      (1 * ((Real.log x) ^ 3 - 3 * (Real.log x) ^ 2 + 6 * Real.log x - 6) +
        x * ((3 * (Real.log x) ^ 2 - 3 * (2 * Real.log x) + 6 * 1 - 0) * x⁻¹)) x := by
    exact hid.fun_mul hcomp
  refine hF.congr_deriv ?_
  field_simp [hx]
  ring

theorem p8_3 : p8_3_stmt := by
  unfold p8_3_stmt
  have hlogc : ContinuousOn Real.log (Set.Icc (1 : ℝ) (Real.exp 1)) :=
    Real.continuousOn_log.mono (fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [hx.1])
  have hcont : ContinuousOn (fun x : ℝ => (Real.log x) ^ 3) (Set.Icc (1 : ℝ) (Real.exp 1)) := by
    exact hlogc.pow 3
  have h1e : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have hint : IntervalIntegrable (fun x : ℝ => (Real.log x) ^ 3) volume (1 : ℝ) (Real.exp 1) :=
    hcont.intervalIntegrable_of_Icc (μ := volume) h1e
  have hF : ∀ x ∈ Set.uIcc (1 : ℝ) (Real.exp 1),
      HasDerivAt (fun y : ℝ => y * ((Real.log y) ^ 3 - 3 * (Real.log y) ^ 2 +
        6 * Real.log y - 6)) ((Real.log x) ^ 3) x := by
    intro x hx
    rw [Set.uIcc_of_le h1e] at hx
    exact hasDerivAt_F83 x (by linarith [hx.1])
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [hInt]
  simp [Real.log_exp, Real.log_one]
  ring

private lemma tendsto_log_one_add_inv_sq :
    Tendsto (fun x : ℝ => Real.log (1 + x⁻¹ ^ 2)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv_sq : Tendsto (fun x : ℝ => x⁻¹ ^ 2) atTop (𝓝 0) := by
    have h := hinv.mul hinv
    simpa [sq] using h
  have hone : Tendsto (fun x : ℝ => 1 + x⁻¹ ^ 2) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv_sq
    simpa using h
  have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hone
  simpa [Function.comp_def, Real.log_one] using h

private lemma tendsto_log_sq_add_one_div_atTop :
    Tendsto (fun x : ℝ => Real.log (x ^ 2 + 1) / x) atTop (𝓝 0) := by
  have hlog_over_x : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa using h
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlog1 := tendsto_log_one_add_inv_sq
  have hlog1_div : Tendsto (fun x : ℝ => Real.log (1 + x⁻¹ ^ 2) / x)
      atTop (𝓝 0) := by
    have h := hlog1.mul hinv
    simpa [div_eq_mul_inv] using h
  have h2log : Tendsto (fun x : ℝ => 2 * Real.log x / x) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hlog_over_x
    simpa [mul_div_assoc] using h
  have hmain : Tendsto (fun x : ℝ =>
      (2 * Real.log x + Real.log (1 + x⁻¹ ^ 2)) / x) atTop (𝓝 0) := by
    have hsum := h2log.add hlog1_div
    have hfun : (fun x : ℝ =>
        2 * Real.log x / x + Real.log (1 + x⁻¹ ^ 2) / x) =
        fun x : ℝ => (2 * Real.log x + Real.log (1 + x⁻¹ ^ 2)) / x := by
      funext x
      ring
    rw [hfun] at hsum
    simpa using hsum
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : x ≠ 0 := hx.ne'
  have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hfac : x ^ 2 + 1 = x ^ 2 * (1 + x⁻¹ ^ 2) := by
    field_simp [hx0]
  rw [hfac, Real.log_mul hx2ne (by positivity), Real.log_pow]
  push_cast
  ring

private lemma tendsto_log_sq_add_one_div_sq_atTop :
    Tendsto (fun x : ℝ => Real.log (x ^ 2 + 1) / x ^ 2) atTop (𝓝 0) := by
  have h := (tendsto_log_sq_add_one_div_atTop).mul tendsto_inv_atTop_zero
  have hfun : (fun x : ℝ => Real.log (x ^ 2 + 1) / x * x⁻¹) =
      fun x : ℝ => Real.log (x ^ 2 + 1) / x ^ 2 := by
    funext x
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow x 2, pow_two]
    ring
  rw [hfun] at h
  simpa using h

private lemma tendsto_two_log_sub_log_sq_add_one :
    Tendsto (fun x : ℝ => 2 * Real.log x - Real.log (x ^ 2 + 1))
      atTop (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ => -Real.log (1 + x⁻¹ ^ 2)) atTop (𝓝 0) := by
    simpa using tendsto_log_one_add_inv_sq.neg
  refine hneg.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : x ≠ 0 := hx.ne'
  have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hfac : x ^ 2 + 1 = x ^ 2 * (1 + x⁻¹ ^ 2) := by
    field_simp [hx0]
  rw [hfac, Real.log_mul hx2ne (by positivity), Real.log_pow]
  push_cast
  ring

private lemma tendsto_arctan_two_atTop :
    Tendsto (fun x : ℝ => 2 * Real.arctan x) atTop (𝓝 Real.pi) := by
  have hbase : Tendsto (fun x : ℝ => Real.arctan x) atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right
      (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / 2)) (a := Real.pi / 2))
  have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hbase
  have hval : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  simpa [hval] using h

private noncomputable def F84 (x : ℝ) : ℝ :=
  ((-(Real.log (x ^ 2 + 1) / x) + 2 * Real.arctan x) -
      Real.log (x ^ 2 + 1) / x ^ 2) +
    (2 * Real.log x - Real.log (x ^ 2 + 1))

private lemma hasDerivAt_F84 {x : ℝ} (hx : 0 < x) :
    HasDerivAt F84 (integrand8_4 x) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hx21 : x ^ 2 + 1 ≠ 0 := by nlinarith [sq_nonneg x]
  have hsqadd : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const 1
  have hlogsq : HasDerivAt (fun y : ℝ => Real.log (y ^ 2 + 1))
      (2 * x / (x ^ 2 + 1)) x := by
    simpa using hsqadd.log hx21
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hT1 : HasDerivAt (fun y : ℝ => -(Real.log (y ^ 2 + 1) / y)) _ x :=
    (hlogsq.fun_div hid hx0).neg
  have hT2 : HasDerivAt (fun y : ℝ => 2 * Real.arctan y) _ x :=
    (Real.hasDerivAt_arctan x).const_mul 2
  have hT3 : HasDerivAt (fun y : ℝ => Real.log (y ^ 2 + 1) / y ^ 2) _ x :=
    hlogsq.fun_div hsq hx2ne
  have hT4 : HasDerivAt (fun y : ℝ => 2 * Real.log y) _ x :=
    (Real.hasDerivAt_log hx0).const_mul 2
  have hT45 : HasDerivAt (fun y : ℝ => 2 * Real.log y - Real.log (y ^ 2 + 1)) _ x :=
    hT4.fun_sub hlogsq
  have hT123 : HasDerivAt (fun y : ℝ =>
      (-(Real.log (y ^ 2 + 1) / y) + 2 * Real.arctan y) -
        Real.log (y ^ 2 + 1) / y ^ 2) _ x :=
    (hT1.fun_add hT2).fun_sub hT3
  have htot : HasDerivAt F84 _ x := hT123.fun_add hT45
  unfold integrand8_4
  refine htot.congr_deriv ?_
  field_simp [hx0, hx2ne, hx21]
  ring

private lemma F84_one : F84 1 = Real.pi / 2 - 3 * Real.log 2 := by
  unfold F84
  rw [Real.arctan_one, Real.log_one]
  norm_num
  ring

private lemma tendsto_F84_atTop : Tendsto F84 atTop (𝓝 Real.pi) := by
  have hL := tendsto_log_sq_add_one_div_atTop
  have hL2 := tendsto_log_sq_add_one_div_sq_atTop
  have h2logL := tendsto_two_log_sub_log_sq_add_one
  have harctan := tendsto_arctan_two_atTop
  have h123 := (hL.neg.add harctan).sub hL2
  have htot := h123.add h2logL
  have hlim : (-0 : ℝ) + Real.pi - 0 + 0 = Real.pi := by ring
  rw [hlim] at htot
  unfold F84
  exact htot

private lemma continuousOn_integrand84 (R : ℝ) :
    ContinuousOn integrand8_4 (Set.Icc (1 : ℝ) R) := by
  unfold integrand8_4
  have hpoly : ContinuousOn (fun x : ℝ => x ^ 2 + 1) (Set.Icc (1 : ℝ) R) :=
    ((continuous_id.pow 2).add continuous_const).continuousOn
  have hlog : ContinuousOn (fun x : ℝ => Real.log (x ^ 2 + 1)) (Set.Icc (1 : ℝ) R) := by
    refine Real.continuousOn_log.comp hpoly ?_
    intro x hx
    change x ^ 2 + 1 ∈ ({0}ᶜ : Set ℝ)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    nlinarith [sq_nonneg x]
  have hnum : ContinuousOn (fun x : ℝ => (x + 2) * Real.log (x ^ 2 + 1))
      (Set.Icc (1 : ℝ) R) :=
    (continuousOn_id.add continuousOn_const).mul hlog
  have hden : ContinuousOn (fun x : ℝ => x ^ 3) (Set.Icc (1 : ℝ) R) :=
    continuousOn_id.pow 3
  refine hnum.div hden ?_
  intro x hx
  have hxpos : 0 < x := by linarith [hx.1]
  exact pow_ne_zero 3 hxpos.ne'

theorem p8_4 : p8_4_stmt := by
  unfold p8_4_stmt
  have hlim : Tendsto (fun R : ℝ => F84 R - F84 1) atTop
      (𝓝 (Real.pi - F84 1)) :=
    tendsto_F84_atTop.sub (tendsto_const_nhds (x := F84 1))
  have hlimval : Real.pi - F84 1 = 3 * Real.log 2 + Real.pi / 2 := by
    rw [F84_one]
    ring_nf
  have hlim' : Tendsto (fun R : ℝ => F84 R - F84 1) atTop
      (𝓝 (3 * Real.log 2 + Real.pi / 2)) := by
    rw [hlimval] at hlim
    exact hlim
  have heq : (fun R : ℝ => F84 R - F84 1) =ᶠ[atTop]
      (fun R : ℝ => ∫ x in (1 : ℝ)..R, integrand8_4 x) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hcont := continuousOn_integrand84 R
    have hint : IntervalIntegrable integrand8_4 volume (1 : ℝ) R :=
      hcont.intervalIntegrable_of_Icc (μ := volume) hR
    have hF : ∀ x ∈ Set.uIcc (1 : ℝ) R, HasDerivAt F84 (integrand8_4 x) x := by
      intro x hx
      rw [Set.uIcc_of_le hR] at hx
      exact hasDerivAt_F84 (by linarith [hx.1])
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint).symm
  exact Tendsto.congr' heq hlim'

theorem p8 : p8_stmt := ⟨p8_1, p8_2, p8_3, p8_4⟩

end

end awesome_exams.ma117.final.y2020_fall.p8
