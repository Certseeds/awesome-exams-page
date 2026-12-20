module

public import awesome_exams.ma117.final.y2018_fall.p13.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p13

open Filter MeasureTheory
open scoped Topology Interval

public section

private noncomputable def P (a r : ℝ) : ℝ :=
  (a / 2) * Real.log (r ^ 2 + 1) - (a / 2) * Real.log 2 - (1 / 2) * Real.log r

private lemma hasDerivAt_G13 (a x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (a / 2) * Real.log (t ^ 2 + 1) - (1 / 2) * Real.log t)
      (integrand a x) x := by
  have hp : 0 < x ^ 2 + 1 := by positivity
  have hpoly0 := (hasDerivAt_pow 2 x).add_const 1
  have hpoly : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * x) x := by
    convert hpoly0 using 1
    simp
  have hlog1 := hpoly.log hp.ne'
  have hterm1 := hlog1.const_mul (a / 2)
  have hlog2 := Real.hasDerivAt_log hx.ne'
  have hterm2 := hlog2.const_mul (-(1 / 2 : ℝ))
  have hsum := hterm1.add hterm2
  convert hsum using 1
  · ext t
    simp [Pi.add_apply]
    ring
  · unfold integrand
    field_simp [hx.ne', hp.ne']
    ring

private lemma integral_partial (a r : ℝ) (hr : 1 ≤ r) :
    (∫ x in (1 : ℝ)..r, integrand a x) = P a r := by
  have hcontInt : ContinuousOn (fun x : ℝ => integrand a x) (Set.Icc (1 : ℝ) r) := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hden1 : ContinuousAt (fun t : ℝ => t ^ 2 + 1) x := by fun_prop
    have hn1 : ContinuousAt (fun t : ℝ => a * t / (t ^ 2 + 1)) x :=
      (continuousAt_const.mul continuousAt_id).div hden1 (by positivity)
    have hn2 : ContinuousAt (fun t : ℝ => 1 / (2 * t)) x := by
      have hden2 : ContinuousAt (fun t : ℝ => 2 * t) x := by fun_prop
      exact continuousAt_const.div hden2 (by positivity)
    unfold integrand
    exact (hn1.sub hn2).continuousWithinAt
  have hint : IntervalIntegrable (fun x : ℝ => integrand a x) volume (1 : ℝ) r :=
    ContinuousOn.intervalIntegrable_of_Icc hr hcontInt
  have hcontG : ContinuousOn
      (fun t : ℝ => (a / 2) * Real.log (t ^ 2 + 1) - (1 / 2) * Real.log t)
      (Set.Icc (1 : ℝ) r) := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hd1 : ContinuousAt (fun t : ℝ => t ^ 2 + 1) x := by fun_prop
    have hlog1 : ContinuousAt (fun t : ℝ => Real.log (t ^ 2 + 1)) x :=
      hd1.log (by positivity)
    have hlog2 : ContinuousAt Real.log x :=
      (Real.hasDerivAt_log hxpos.ne').continuousAt
    exact ((continuousAt_const.mul hlog1).sub
      (continuousAt_const.mul hlog2)).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo (1 : ℝ) r,
      HasDerivAt (fun t : ℝ => (a / 2) * Real.log (t ^ 2 + 1) - (1 / 2) * Real.log t)
        (integrand a x) x := by
    intro x hx
    exact hasDerivAt_G13 a x (by linarith [hx.1])
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hcontG hderiv hint
  rw [hFTC]
  unfold P
  simp only [Real.log_one, mul_zero, sub_zero]
  have h1 : (1 : ℝ) ^ 2 + 1 = 2 := by norm_num
  rw [h1]
  ring

private lemma log_split (r : ℝ) (hr : 0 < r) :
    Real.log (r ^ 2 + 1) = 2 * Real.log r + Real.log (1 + (r⁻¹) ^ 2) := by
  have hrne : r ≠ 0 := hr.ne'
  have hfac : r ^ 2 + 1 = r * r * (1 + (r⁻¹) ^ 2) := by
    field_simp [hrne]
  have hpos : 1 + (r⁻¹) ^ 2 ≠ 0 := by positivity
  rw [hfac, Real.log_mul (mul_ne_zero hrne hrne) hpos, Real.log_mul hrne hrne]
  ring

private lemma P_shift (a r : ℝ) (hr : 0 < r) :
    P a r = (a - 1 / 2) * Real.log r +
      (a / 2) * Real.log (1 + (r⁻¹) ^ 2) - (a / 2) * Real.log 2 := by
  unfold P
  rw [log_split r hr]
  ring

private lemma tendsto_log_one_add_inv_sq :
    Tendsto (fun r : ℝ => Real.log (1 + (r⁻¹) ^ 2)) atTop (𝓝 (0 : ℝ)) := by
  have hinv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hsq : Tendsto (fun r : ℝ => (r⁻¹) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have h := hinv.pow 2
    simpa using h
  have hcont : ContinuousAt (fun u : ℝ => Real.log (1 + u)) 0 := by
    have hlog : ContinuousAt Real.log ((fun u : ℝ => 1 + u) 0) := by simp
    have hadd : ContinuousAt (fun u : ℝ => 1 + u) 0 := by fun_prop
    simpa [Function.comp_def] using hlog.comp hadd
  have hcomp := hcont.tendsto.comp hsq
  simpa [Function.comp_def] using hcomp

private lemma tendsto_Q (a : ℝ) :
    Tendsto (fun r : ℝ => (a / 2) * Real.log (1 + (r⁻¹) ^ 2) - (a / 2) * Real.log 2)
      atTop (𝓝 (-(a / 2) * Real.log 2)) := by
  have h1 : Tendsto (fun r : ℝ => (a / 2) * Real.log (1 + (r⁻¹) ^ 2))
      atTop (𝓝 ((a / 2) * 0)) :=
    Filter.Tendsto.const_mul (a / 2) tendsto_log_one_add_inv_sq
  have h2 := h1.sub (tendsto_const_nhds (x := (a / 2) * Real.log 2))
  simpa using h2

private lemma tendsto_integral_half :
    Tendsto (fun r : ℝ => ∫ x in (1 : ℝ)..r, integrand (1 / 2) x)
      atTop (𝓝 (-(Real.log 2) / 4)) := by
  have hQ := tendsto_Q (1 / 2 : ℝ)
  have hQ' : Tendsto
      (fun r : ℝ => (1 / 2 / 2) * Real.log (1 + (r⁻¹) ^ 2) -
        (1 / 2 / 2) * Real.log 2) atTop (𝓝 (-(Real.log 2) / 4)) := by
    convert hQ using 2
    ring
  have hPlim : Tendsto (fun r : ℝ => P (1 / 2) r) atTop (𝓝 (-(Real.log 2) / 4)) := by
    refine Tendsto.congr' ?_ hQ'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [P_shift (1 / 2) r hr]
    ring
  refine Tendsto.congr' ?_ hPlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact (integral_partial (1 / 2) r hr).symm

theorem p13 : p13_stmt := by
  constructor
  · intro a
    constructor
    · intro hconv
      unfold ImproperConvergesAtTop at hconv
      rcases hconv with ⟨L, hL⟩
      have hPlim : Tendsto (fun r : ℝ => P a r) atTop (𝓝 L) := by
        refine Tendsto.congr' ?_ hL
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        exact integral_partial a r hr
      have hPshift : Tendsto
          (fun r : ℝ => (a - 1 / 2) * Real.log r +
            ((a / 2) * Real.log (1 + (r⁻¹) ^ 2) - (a / 2) * Real.log 2))
          atTop (𝓝 L) := by
        refine Tendsto.congr' ?_ hPlim
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        rw [P_shift a r hr]
        ring
      have hQ := tendsto_Q a
      have hsub := hPshift.sub hQ
      have hA : Tendsto (fun r : ℝ => (a - 1 / 2) * Real.log r)
          atTop (𝓝 (L - (-(a / 2) * Real.log 2))) := by
        refine Tendsto.congr' ?_ hsub
        filter_upwards with r
        ring
      by_contra hne
      have hcne : a - 1 / 2 ≠ 0 := sub_ne_zero.mpr hne
      have hlog_tend0 := hA.div_const (a - 1 / 2)
      have hlog_tend : Tendsto (fun r : ℝ => Real.log r) atTop
          (𝓝 ((L - (-(a / 2) * Real.log 2)) / (a - 1 / 2))) := by
        refine Tendsto.congr' ?_ hlog_tend0
        filter_upwards with r
        have h2 : a * 2 - 1 ≠ 0 := by
          intro h
          apply hcne
          linarith
        field_simp [h2]
      exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_log_atTop _
        hlog_tend
    · intro ha
      rw [ha]
      unfold ImproperConvergesAtTop
      exact ⟨-(Real.log 2) / 4, tendsto_integral_half⟩
  · exact tendsto_integral_half

end

end awesome_exams.ma117.final.y2018_fall.p13
