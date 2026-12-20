module

public import awesome_exams.ma117.final.y2018_fall.p15.statement
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p15

open MeasureTheory
open scoped Interval

public section

private lemma hasDerivAt_G15 (x : ℝ) :
    HasDerivAt (fun t : ℝ => -t * Real.cos t + Real.sin t) (x * Real.sin x) x := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hcos := Real.hasDerivAt_cos x
  have h1 := hid.mul hcos
  have hneg := h1.neg
  have hsin := Real.hasDerivAt_sin x
  have hadd := hneg.add hsin
  convert hadd using 1
  · ext t
    simp [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
  · ring

private lemma integral_x_sin :
    (∫ x in (0 : ℝ)..(Real.pi / 2), x * Real.sin x) = 1 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ => -t * Real.cos t + Real.sin t) (x * Real.sin x) x :=
    fun x _ => hasDerivAt_G15 x
  have hcont : Continuous fun x : ℝ => x * Real.sin x := by fun_prop
  have hint : IntervalIntegrable (fun x : ℝ => x * Real.sin x) volume (0 : ℝ) (Real.pi / 2) :=
    hcont.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hG0 : -(0 : ℝ) * Real.cos 0 + Real.sin 0 = 0 := by simp
  have hGpi : -(Real.pi / 2) * Real.cos (Real.pi / 2) + Real.sin (Real.pi / 2) = 1 := by
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hFTC, hGpi, hG0]
  norm_num

theorem p15 : p15_stmt := by
  intro f hcont heq
  let C : ℝ := ∫ t in (0 : ℝ)..(Real.pi / 4), f (2 * t)
  let I : ℝ := ∫ x in (0 : ℝ)..(Real.pi / 2), f x
  have hsub : C = I / 2 := by
    dsimp [C, I]
    have hcomp := intervalIntegral.integral_comp_mul_left (f := f) (a := (0 : ℝ))
      (b := Real.pi / 4) (c := (2 : ℝ)) (by norm_num)
    rw [hcomp]
    have hs : (2 : ℝ) * 0 = 0 := by ring
    have hsb : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [hs, hsb]
    simp only [smul_eq_mul]
    ring
  have hI_split : I = 1 + (Real.pi / 2) * C := by
    dsimp [I]
    have hcongr : (∫ x in (0 : ℝ)..(Real.pi / 2), f x) =
        ∫ x in (0 : ℝ)..(Real.pi / 2), (x * Real.sin x + C) := by
      apply intervalIntegral.integral_congr
      intro x _
      simpa [C] using heq x
    rw [hcongr]
    have hcont_sin : Continuous fun x : ℝ => x * Real.sin x := by fun_prop
    have hint_sin : IntervalIntegrable (fun x : ℝ => x * Real.sin x)
        volume (0 : ℝ) (Real.pi / 2) := hcont_sin.intervalIntegrable _ _
    have hint_const : IntervalIntegrable (fun _ : ℝ => C) volume (0 : ℝ) (Real.pi / 2) :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add hint_sin hint_const]
    rw [integral_x_sin]
    have hconstint : (∫ x in (0 : ℝ)..(Real.pi / 2), C) = C * (Real.pi / 2) := by
      simp [intervalIntegral.integral_const]
      ring
    rw [hconstint]
    ring
  have hI_eq : I = 1 + (Real.pi / 4) * I := by
    have h1 := hI_split
    rw [hsub] at h1
    have h2 : (Real.pi / 2) * (I / 2) = (Real.pi / 4) * I := by ring
    rw [h2] at h1
    exact h1
  have hgoal : I = 4 / (4 - Real.pi) := by
    have hden : 4 - Real.pi ≠ 0 := by linarith [Real.pi_lt_four]
    have hmul : I * (4 - Real.pi) = 4 := by nlinarith [hI_eq]
    field_simp [hden]
    exact hmul
  exact hgoal

end

end awesome_exams.ma117.final.y2018_fall.p15
