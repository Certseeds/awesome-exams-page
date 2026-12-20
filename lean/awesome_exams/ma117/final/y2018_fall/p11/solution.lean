module

public import awesome_exams.ma117.final.y2018_fall.p11.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p11

open MeasureTheory
open scoped Interval

public section

private lemma exp_neg_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 := by
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith)

private lemma exp_diff_pos {x : ℝ} (hx : 0 < x) : 0 < Real.exp x - Real.exp (-x) := by
  have hE1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hEm1 : Real.exp (-x) < 1 := exp_neg_lt_one hx
  linarith

private lemma hasDerivAt_y (x : ℝ) (hx : 0 < x) :
    HasDerivAt y (yDeriv x) x := by
  have hEpos : 0 < Real.exp x := Real.exp_pos x
  have hE1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hdenpos : 0 < Real.exp x + 1 := by positivity
  have hnum : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp x) x := by
    simpa using (Real.hasDerivAt_exp x).sub_const 1
  have hden : HasDerivAt (fun t : ℝ => Real.exp t + 1) (Real.exp x) x := by
    simpa using (Real.hasDerivAt_exp x).add_const 1
  have hquot0 := hnum.div hden (by positivity)
  have hquot_fun : ((fun t : ℝ => Real.exp t - 1) / fun t : ℝ => Real.exp t + 1) =
      fun t : ℝ => (Real.exp t - 1) / (Real.exp t + 1) := by
    funext t
    simp [Pi.div_apply]
  have hquot_val : (Real.exp x * (Real.exp x + 1) - (Real.exp x - 1) * Real.exp x) /
      (Real.exp x + 1) ^ 2 = 2 * Real.exp x / (Real.exp x + 1) ^ 2 := by ring
  rw [hquot_fun, hquot_val] at hquot0
  have hu_pos : 0 < (Real.exp x - 1) / (Real.exp x + 1) := by
    apply div_pos (by linarith) (by positivity)
  have hlog := hquot0.log hu_pos.ne'
  have hlog_fun : (fun t : ℝ => Real.log ((Real.exp t - 1) / (Real.exp t + 1))) = y := by
    funext t
    rfl
  rw [hlog_fun] at hlog
  have hexp2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [show 2 * x = x + x by ring, Real.exp_add]
  convert hlog using 1
  unfold yDeriv
  rw [hexp2]
  have hE0 : Real.exp x ≠ 0 := hEpos.ne'
  have hEp1 : Real.exp x + 1 ≠ 0 := hdenpos.ne'
  have hEm1 : Real.exp x - 1 ≠ 0 := by linarith
  have hE2b : -1 + Real.exp x ^ 2 ≠ 0 := by nlinarith
  field_simp [hE0, hEp1, hEm1, hE2b]
  rw [show (Real.exp x + 1) * (Real.exp x - 1) = Real.exp x ^ 2 - 1 by ring]
  rw [div_self (by nlinarith : Real.exp x ^ 2 - 1 ≠ 0)]

private noncomputable def G (x : ℝ) : ℝ :=
  Real.log (Real.exp x - Real.exp (-x))

private lemma hasDerivAt_G (x : ℝ) (hx : 0 < x) :
    HasDerivAt G ((Real.exp x + Real.exp (-x)) / (Real.exp x - Real.exp (-x))) x := by
  unfold G
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := by
    have h := (hasDerivAt_id x).neg
    convert h using 1
    ext t
    rfl
  have hout := (Real.hasDerivAt_exp (-x)).comp x hneg
  have hval : Real.exp (-x) * (-1) = -Real.exp (-x) := by ring
  rw [hval] at hout
  have hout_fun : (Real.exp ∘ fun t : ℝ => -t) = fun t : ℝ => Real.exp (-t) := by
    funext t
    rfl
  rw [hout_fun] at hout
  have hinner0 := (Real.hasDerivAt_exp x).sub hout
  have hinner_fun : (Real.exp - fun t : ℝ => Real.exp (-t)) =
      fun t : ℝ => Real.exp t - Real.exp (-t) := by
    funext t
    simp [Pi.sub_apply]
  have hinner_val : Real.exp x - (-Real.exp (-x)) = Real.exp x + Real.exp (-x) := by ring
  rw [hinner_fun, hinner_val] at hinner0
  have hdiffpos := exp_diff_pos hx
  have hlog0 := hinner0.log hdiffpos.ne'
  exact hlog0

private lemma yDeriv_eq_two_div (x : ℝ) (hx : 0 < x) :
    yDeriv x = 2 / (Real.exp x - Real.exp (-x)) := by
  unfold yDeriv
  have hEpos : 0 < Real.exp x := Real.exp_pos x
  have hE1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hdiffpos : 0 < Real.exp x - Real.exp (-x) := exp_diff_pos hx
  have hexp2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [show 2 * x = x + x by ring, Real.exp_add]
  rw [hexp2, Real.exp_neg]
  have hE2 : Real.exp x * Real.exp x - 1 ≠ 0 := by
    have : 1 < Real.exp x * Real.exp x := by nlinarith
    linarith
  field_simp [hEpos.ne', hdiffpos.ne', hE2]

private lemma sqrt_arc_eq (x : ℝ) (hx : 0 < x) :
    Real.sqrt (1 + (yDeriv x) ^ 2) =
      (Real.exp x + Real.exp (-x)) / (Real.exp x - Real.exp (-x)) := by
  rw [yDeriv_eq_two_div x hx]
  have hdiffpos : 0 < Real.exp x - Real.exp (-x) := exp_diff_pos hx
  have hsumpos : 0 < Real.exp x + Real.exp (-x) := by positivity
  have hsq : 1 + (2 / (Real.exp x - Real.exp (-x))) ^ 2 =
      ((Real.exp x + Real.exp (-x)) / (Real.exp x - Real.exp (-x))) ^ 2 := by
    have hE := Real.exp_pos x
    have hprod : Real.exp x * Real.exp (-x) = 1 := by
      rw [Real.exp_neg, mul_inv_cancel₀ hE.ne']
    field_simp [hdiffpos.ne']
    nlinarith [hprod]
  rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hsumpos hdiffpos)]

private lemma cont_ratio (x : ℝ) (hx : 0 < x) :
    ContinuousAt (fun t : ℝ => (Real.exp t + Real.exp (-t)) /
      (Real.exp t - Real.exp (-t))) x := by
  have hdiffpos : 0 < Real.exp x - Real.exp (-x) := exp_diff_pos hx
  have hnum : ContinuousAt (fun t : ℝ => Real.exp t + Real.exp (-t)) x := by fun_prop
  have hden : ContinuousAt (fun t : ℝ => Real.exp t - Real.exp (-t)) x := by fun_prop
  exact hnum.div hden hdiffpos.ne'

theorem p11 : p11_stmt := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog23 : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hxpos_of_mem : ∀ x ∈ Set.Icc (Real.log 2) (Real.log 3), 0 < x := by
    intro x hx
    linarith [hx.1]
  have hcontG : ContinuousOn G (Set.Icc (Real.log 2) (Real.log 3)) := by
    intro x hx
    have hxpos := hxpos_of_mem x hx
    have hdiffpos := exp_diff_pos hxpos
    have hin : ContinuousAt (fun t : ℝ => Real.exp t - Real.exp (-t)) x := by fun_prop
    have hlog : ContinuousAt (fun t : ℝ => Real.log (Real.exp t - Real.exp (-t))) x :=
      hin.log hdiffpos.ne'
    exact hlog.continuousWithinAt
  have hcont_f' : ContinuousOn (fun x : ℝ => Real.sqrt (1 + (yDeriv x) ^ 2))
      (Set.Icc (Real.log 2) (Real.log 3)) := by
    have hcont_ratio_Icc : ContinuousOn (fun x : ℝ =>
        (Real.exp x + Real.exp (-x)) / (Real.exp x - Real.exp (-x)))
        (Set.Icc (Real.log 2) (Real.log 3)) := by
      intro x hx
      exact (cont_ratio x (hxpos_of_mem x hx)).continuousWithinAt
    refine hcont_ratio_Icc.congr ?_
    intro x hx
    exact sqrt_arc_eq x (hxpos_of_mem x hx)
  have hderiv : ∀ x ∈ Set.Ioo (Real.log 2) (Real.log 3),
      HasDerivAt G (Real.sqrt (1 + (yDeriv x) ^ 2)) x := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    rw [sqrt_arc_eq x hxpos]
    exact hasDerivAt_G x hxpos
  have hint : IntervalIntegrable (fun x : ℝ => Real.sqrt (1 + (yDeriv x) ^ 2))
      volume (Real.log 2) (Real.log 3) :=
    ContinuousOn.intervalIntegrable_of_Icc hlog23.le hcont_f'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlog23.le hcontG hderiv hint
  have hG2 : G (Real.log 2) = Real.log (3 / 2) := by
    unfold G
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have harg : (2 : ℝ) - 2⁻¹ = 3 / 2 := by norm_num
    rw [harg]
  have hG3 : G (Real.log 3) = Real.log (8 / 3) := by
    unfold G
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    have harg : (3 : ℝ) - 3⁻¹ = 8 / 3 := by norm_num
    rw [harg]
  constructor
  · intro x hx
    exact hasDerivAt_y x (by linarith [hx.1])
  · calc ∫ x in (Real.log 2)..(Real.log 3), Real.sqrt (1 + (yDeriv x) ^ 2)
        = G (Real.log 3) - G (Real.log 2) := hFTC
      _ = Real.log (8 / 3) - Real.log (3 / 2) := by rw [hG3, hG2]
      _ = Real.log (16 / 9) := by
        rw [← Real.log_div (by norm_num : (8 / 3 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
        norm_num

end

end awesome_exams.ma117.final.y2018_fall.p11
