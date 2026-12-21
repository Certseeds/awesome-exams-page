module

public import awesome_exams.ma127.final.y2020_spring.p10.statement

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p10

open MeasureTheory

public section

private lemma curveDx10_eq (t : ℝ) : curveDx10 t = 1 := by
  unfold curveDx10
  have hfun : (fun s : ℝ => (curve10 s).1) = id := by
    funext s
    simp [curve10]
  change deriv (fun s : ℝ => (curve10 s).1) t = 1
  rw [hfun]
  exact (hasDerivAt_id t).deriv

private lemma curveDy10_eq (t : ℝ) : curveDy10 t = Real.cos t := by
  unfold curveDy10
  have hfun : (fun s : ℝ => (curve10 s).2) = Real.sin := by
    funext s
    simp [curve10]
  change deriv (fun s : ℝ => (curve10 s).2) t = Real.cos t
  rw [hfun]
  exact (Real.hasDerivAt_sin t).deriv

private lemma lineIntegrand10_eq (t : ℝ) :
    lineIntegrand10 t = t ^ 2 * Real.sin (2 * t) := by
  unfold lineIntegrand10
  rw [curveDx10_eq t, curveDy10_eq t]
  unfold P10 Q10 curve10
  simp only [mul_one]
  rw [Real.sin_two_mul t]
  ring

private noncomputable def antideriv10 (t : ℝ) : ℝ :=
  (-(1 / 2 : ℝ)) * (t ^ 2 * Real.cos (2 * t)) +
    (1 / 2 : ℝ) * (t * Real.sin (2 * t)) +
    (1 / 4 : ℝ) * Real.cos (2 * t)

private lemma cos2_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t := by
  have h2s : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have hcomp := (Real.hasDerivAt_cos (2 * t)).comp t h2s
  simpa [Function.comp_def, mul_comm] using hcomp

private lemma sin2_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (Real.cos (2 * t) * 2) t := by
  have h2s : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have hcomp := (Real.hasDerivAt_sin (2 * t)).comp t h2s
  simpa [Function.comp_def, mul_comm] using hcomp

private lemma antideriv10_hasDerivAt (t : ℝ) :
    HasDerivAt antideriv10 (t ^ 2 * Real.sin (2 * t)) t := by
  have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hA : HasDerivAt (fun s : ℝ => (-(1 / 2 : ℝ)) * (s ^ 2 * Real.cos (2 * s)))
      ((-(1 / 2 : ℝ)) * ((2 * t) * Real.cos (2 * t) + t ^ 2 * (-Real.sin (2 * t) * 2))) t :=
    (hpow.mul (cos2_hasDerivAt t)).const_mul (-(1 / 2 : ℝ))
  have hB : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * (s * Real.sin (2 * s)))
      ((1 / 2 : ℝ) * (1 * Real.sin (2 * t) + t * (Real.cos (2 * t) * 2))) t :=
    ((hasDerivAt_id t).mul (sin2_hasDerivAt t)).const_mul (1 / 2 : ℝ)
  have hC : HasDerivAt (fun s : ℝ => (1 / 4 : ℝ) * Real.cos (2 * s))
      ((1 / 4 : ℝ) * (-Real.sin (2 * t) * 2)) t :=
    (cos2_hasDerivAt t).const_mul (1 / 4 : ℝ)
  have hsum := (hA.add hB).add hC
  have hfuneq : antideriv10 = fun s : ℝ =>
      (-(1 / 2 : ℝ)) * (s ^ 2 * Real.cos (2 * s)) +
        (1 / 2 : ℝ) * (s * Real.sin (2 * s)) +
        (1 / 4 : ℝ) * Real.cos (2 * s) := rfl
  rw [hfuneq]
  convert hsum using 1
  ring

theorem p10 : p10_stmt := by
  unfold p10_stmt lineIntegral10
  have hcongr : (fun t : ℝ => lineIntegrand10 t) = fun t : ℝ => t ^ 2 * Real.sin (2 * t) := by
    funext t
    exact lineIntegrand10_eq t
  rw [hcongr]
  have hle : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hcont : ContinuousOn antideriv10 (Set.Icc 0 Real.pi) := by
    unfold antideriv10
    fun_prop
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt antideriv10 (t ^ 2 * Real.sin (2 * t)) t := by
    intro t _
    exact antideriv10_hasDerivAt t
  have hint : IntervalIntegrable (fun t : ℝ => t ^ 2 * Real.sin (2 * t)) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont hderiv hint]
  unfold antideriv10
  rw [show 2 * Real.pi = 2 * Real.pi from rfl, Real.sin_two_pi, Real.cos_two_pi]
  norm_num
  ring

end

end awesome_exams.ma127.final.y2020_spring.p10
