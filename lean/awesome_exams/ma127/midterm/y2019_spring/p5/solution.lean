module

public import awesome_exams.ma127.midterm.y2019_spring.p5.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p5

open MeasureTheory
open scoped Interval

@[expose] public section

private lemma pi_div_two_pos : (0 : ℝ) < Real.pi / 2 := by
  linarith [Real.pi_pos]

private lemma speed5_eq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    speed5 t = 3 * Real.sin t * Real.cos t := by
  have hsin : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hcos : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [ht.1, Real.pi_pos]) ht.2
  unfold speed5 dx5 dy5
  have hsq : (-3 * (Real.cos t) ^ 2 * Real.sin t) ^ 2 +
      (3 * (Real.sin t) ^ 2 * Real.cos t) ^ 2 =
      (3 * Real.sin t * Real.cos t) ^ 2 := by
    linear_combination
      (9 * (Real.sin t) ^ 2 * (Real.cos t) ^ 2) * Real.sin_sq_add_cos_sq t
  rw [hsq, Real.sqrt_sq]
  have hnonneg : 0 ≤ 3 * Real.sin t * Real.cos t := by positivity
  exact hnonneg

private lemma hasDerivAt_F1 (t : ℝ) :
    HasDerivAt (fun x : ℝ => (3 : ℝ) / 2 * (Real.sin x) ^ 2)
      (3 * Real.sin t * Real.cos t) t := by
  have hsinpow : HasDerivAt (fun x : ℝ => (Real.sin x) ^ 2)
      (2 * Real.sin t * Real.cos t) t := by
    have h := (Real.hasDerivAt_sin t).pow 2
    convert h using 1
    norm_num
  have h := hsinpow.const_mul ((3 : ℝ) / 2)
  convert h using 1
  ring

private lemma hasDerivAt_F2 (t : ℝ) :
    HasDerivAt (fun x : ℝ => 6 * Real.pi / 5 * (Real.sin x) ^ 5)
      (6 * Real.pi * (Real.sin t) ^ 4 * Real.cos t) t := by
  have hsinpow : HasDerivAt (fun x : ℝ => (Real.sin x) ^ 5)
      (5 * (Real.sin t) ^ 4 * Real.cos t) t := by
    have h := (Real.hasDerivAt_sin t).pow 5
    convert h using 1
  have h := hsinpow.const_mul (6 * Real.pi / 5)
  convert h using 1
  ring

private lemma integral_speed5_eq :
    ∫ t in (0 : ℝ)..(Real.pi / 2), speed5 t =
      ∫ t in (0 : ℝ)..(Real.pi / 2), 3 * Real.sin t * Real.cos t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (le_of_lt pi_div_two_pos)] at ht
  exact speed5_eq t ht

private lemma integral_rot_eq :
    ∫ t in (0 : ℝ)..(Real.pi / 2),
        2 * Real.pi * (Real.sin t) ^ 3 * speed5 t =
      ∫ t in (0 : ℝ)..(Real.pi / 2),
        6 * Real.pi * (Real.sin t) ^ 4 * Real.cos t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (le_of_lt pi_div_two_pos)] at ht
  change 2 * Real.pi * (Real.sin t) ^ 3 * speed5 t =
    6 * Real.pi * (Real.sin t) ^ 4 * Real.cos t
  rw [speed5_eq t ht]
  ring

theorem p5_1 : p5_1_stmt := by
  unfold p5_1_stmt
  rw [integral_speed5_eq]
  have hint : IntervalIntegrable (fun t : ℝ => 3 * Real.sin t * Real.cos t)
      volume 0 (Real.pi / 2) := by
    have hcont : Continuous (fun t : ℝ => 3 * Real.sin t * Real.cos t) := by
      fun_prop
    exact hcont.intervalIntegrable 0 (Real.pi / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => (3 : ℝ) / 2 * (Real.sin x) ^ 2)
    (fun t _ => hasDerivAt_F1 t) hint]
  rw [Real.sin_pi_div_two, Real.sin_zero]
  norm_num

theorem p5_2 : p5_2_stmt := by
  unfold p5_2_stmt
  rw [integral_rot_eq]
  have hint : IntervalIntegrable
      (fun t : ℝ => 6 * Real.pi * (Real.sin t) ^ 4 * Real.cos t)
      volume 0 (Real.pi / 2) := by
    have hcont : Continuous (fun t : ℝ => 6 * Real.pi * (Real.sin t) ^ 4 * Real.cos t) := by
      fun_prop
    exact hcont.intervalIntegrable 0 (Real.pi / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => 6 * Real.pi / 5 * (Real.sin x) ^ 5)
    (fun t _ => hasDerivAt_F2 t) hint]
  rw [Real.sin_pi_div_two, Real.sin_zero]
  norm_num

end

end awesome_exams.ma127.midterm.y2019_spring.p5
