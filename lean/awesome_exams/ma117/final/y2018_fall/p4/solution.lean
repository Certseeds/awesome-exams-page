module

public import awesome_exams.ma117.final.y2018_fall.p4.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p4

open MeasureTheory
open scoped Interval

public section

private noncomputable def Fexp (u : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..u, Real.exp (-(t ^ 2))

private noncomputable def FexpMul (u : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..u, t * Real.exp (-(t ^ 2))

private lemma hasDerivAt_Fexp (u : ℝ) :
    HasDerivAt Fexp (Real.exp (-(u ^ 2))) u := by
  have hcont : Continuous fun t : ℝ => Real.exp (-(t ^ 2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable (1 : ℝ) u)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt

private lemma hasDerivAt_FexpMul (u : ℝ) :
    HasDerivAt FexpMul (u * Real.exp (-(u ^ 2))) u := by
  have hcont : Continuous fun t : ℝ => t * Real.exp (-(t ^ 2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable (1 : ℝ) u)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt

private lemma f_eq (x : ℝ) : f x = x ^ 2 * Fexp (x ^ 2) - FexpMul (x ^ 2) := by
  unfold f Fexp FexpMul
  have hcont1 : Continuous fun t : ℝ => Real.exp (-(t ^ 2)) := by fun_prop
  have hcont2 : Continuous fun t : ℝ => t * Real.exp (-(t ^ 2)) := by fun_prop
  have hint1 : IntervalIntegrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume (1 : ℝ) (x ^ 2) :=
    hcont1.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t : ℝ => t * Real.exp (-(t ^ 2))) volume (1 : ℝ) (x ^ 2) :=
    hcont2.intervalIntegrable _ _
  have hsplit : (∫ t in (1 : ℝ)..(x ^ 2), (x ^ 2 - t) * Real.exp (-(t ^ 2))) =
      ∫ t in (1 : ℝ)..(x ^ 2),
        (x ^ 2 * Real.exp (-(t ^ 2)) - t * Real.exp (-(t ^ 2))) := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hsplit, intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul]
  · exact hint1.const_mul (x ^ 2)
  · exact hint2

private lemma Fexp_pos_of_one_lt (u : ℝ) (hu : 1 < u) : 0 < Fexp u := by
  unfold Fexp
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · have hcont : Continuous fun t : ℝ => Real.exp (-(t ^ 2)) := by fun_prop
    exact hcont.intervalIntegrable (1 : ℝ) u
  · intro t _
    positivity
  · exact hu

private lemma Fexp_neg_of_lt_one (u : ℝ) (hu : u < 1) : Fexp u < 0 := by
  unfold Fexp
  have hpos : 0 < ∫ t in u..(1 : ℝ), Real.exp (-(t ^ 2)) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · have hcont : Continuous fun t : ℝ => Real.exp (-(t ^ 2)) := by fun_prop
      exact hcont.intervalIntegrable u (1 : ℝ)
    · intro t _
      positivity
    · exact hu
  have hsymm : (∫ t in (1 : ℝ)..u, Real.exp (-(t ^ 2))) =
      -∫ t in u..(1 : ℝ), Real.exp (-(t ^ 2)) := by
    rw [intervalIntegral.integral_symm (f := fun t : ℝ =>
      Real.exp (-(t ^ 2))) (a := u) (b := (1 : ℝ))]
  rw [hsymm]
  linarith

private lemma hasDerivAt_f (x : ℝ) :
    HasDerivAt f (2 * x * Fexp (x ^ 2)) x := by
  have hx2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hA0 := (hasDerivAt_Fexp (x ^ 2)).comp x hx2
  have hA : HasDerivAt (fun y : ℝ => Fexp (y ^ 2))
      (Real.exp (-((x ^ 2) ^ 2)) * (2 * x)) x := by
    simpa [Function.comp_def] using hA0
  have hB0 := (hasDerivAt_FexpMul (x ^ 2)).comp x hx2
  have hB : HasDerivAt (fun y : ℝ => FexpMul (y ^ 2))
      (((x ^ 2) * Real.exp (-((x ^ 2) ^ 2))) * (2 * x)) x := by
    simpa [Function.comp_def] using hB0
  have hprod : HasDerivAt (fun y : ℝ => y ^ 2 * Fexp (y ^ 2))
      ((2 * x) * Fexp (x ^ 2) + x ^ 2 *
        (Real.exp (-((x ^ 2) ^ 2)) * (2 * x))) x :=
    hx2.mul hA
  have hsub := hprod.sub hB
  have heq : ((fun y : ℝ => y ^ 2 * Fexp (y ^ 2)) - (fun y : ℝ => FexpMul (y ^ 2))) = f := by
    funext y
    simp only [Pi.sub_apply]
    rw [f_eq y]
  rw [heq] at hsub
  convert hsub using 1
  ring

theorem p4 : p4_stmt := by
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (2 * x * Fexp (x ^ 2)) x := hasDerivAt_f
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (hf_deriv x).continuousAt
  have hmain : ∀ x : ℝ, HasDerivAt f
      (2 * x * (∫ t in (1 : ℝ)..(x ^ 2), Real.exp (-(t ^ 2)))) x := by
    intro x
    simpa [Fexp] using hf_deriv x
  refine ⟨hmain, ?_, ?_, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 0) hf_cont.continuousOn
    intro x hx
    rw [interior_Ioo] at hx
    have hdx : deriv f x = 2 * x * Fexp (x ^ 2) := (hf_deriv x).deriv
    rw [hdx]
    have hx2lt : x ^ 2 < 1 := by
      nlinarith [mul_pos (by linarith [hx.1] : 0 < 1 + x)
        (by linarith [hx.2] : 0 < 1 - x)]
    have hFneg : Fexp (x ^ 2) < 0 := Fexp_neg_of_lt_one _ hx2lt
    have h2xneg : 2 * x < 0 := by linarith [hx.2]
    exact mul_pos_of_neg_of_neg h2xneg hFneg
  · apply strictMonoOn_of_deriv_pos (convex_Ioi (1 : ℝ)) hf_cont.continuousOn
    intro x hx
    rw [interior_Ioi] at hx
    have hdx : deriv f x = 2 * x * Fexp (x ^ 2) := (hf_deriv x).deriv
    rw [hdx]
    have hx1 : (1 : ℝ) < x := by simpa using hx
    have hx2gt : 1 < x ^ 2 := by
      nlinarith [mul_pos (by linarith: 0 < x - 1) (by linarith: 0 < x + 1)]
    have hFpos : 0 < Fexp (x ^ 2) := Fexp_pos_of_one_lt _ hx2gt
    exact mul_pos (by linarith) hFpos
  · apply strictAntiOn_of_deriv_neg (convex_Iio (-1 : ℝ)) hf_cont.continuousOn
    intro x hx
    rw [interior_Iio] at hx
    have hdx : deriv f x = 2 * x * Fexp (x ^ 2) := (hf_deriv x).deriv
    rw [hdx]
    have hx1 : x < (-1 : ℝ) := by simpa using hx
    have hx2gt : 1 < x ^ 2 := by
      nlinarith [mul_pos_of_neg_of_neg (by linarith : x + 1 < 0)
        (by linarith : x - 1 < 0)]
    have hFpos : 0 < Fexp (x ^ 2) := Fexp_pos_of_one_lt _ hx2gt
    have h2xneg : 2 * x < 0 := by linarith
    exact mul_neg_of_neg_of_pos h2xneg hFpos
  · apply strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) 1) hf_cont.continuousOn
    intro x hx
    rw [interior_Ioo] at hx
    have hdx : deriv f x = 2 * x * Fexp (x ^ 2) := (hf_deriv x).deriv
    rw [hdx]
    have hx2lt : x ^ 2 < 1 := by
      nlinarith [mul_pos (by linarith [hx.1] : 0 < 1 + x)
        (by linarith [hx.2] : 0 < 1 - x)]
    have hFneg : Fexp (x ^ 2) < 0 := Fexp_neg_of_lt_one _ hx2lt
    exact mul_neg_of_pos_of_neg (by linarith [hx.1]) hFneg

end

end awesome_exams.ma117.final.y2018_fall.p4
