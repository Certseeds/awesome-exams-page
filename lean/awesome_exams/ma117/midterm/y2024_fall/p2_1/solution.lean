module

public import awesome_exams.ma117.midterm.y2024_fall.p2_1.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p2_1

open MeasureTheory

public section

private lemma continuous_g1 :
    Continuous (fun x : ℝ => Real.sqrt (1 - (x - 1) ^ 2)) := by
  fun_prop

private lemma continuous_g2 :
    Continuous (fun x : ℝ => -Real.sqrt (4 - (x - 4) ^ 2)) := by
  fun_prop

private lemma integral_disk_two :
    (∫ u in (-2 : ℝ)..2, Real.sqrt (4 - u ^ 2)) = 2 * Real.pi := by
  have hderiv : ∀ v ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ => 2 * v) 2 v := by
    intro v _
    simpa using (hasDerivAt_id v).const_mul (2 : ℝ)
  have h'cont : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Set.uIcc (-1 : ℝ) 1) :=
    continuousOn_const
  have hg : Continuous (fun u : ℝ => Real.sqrt (4 - u ^ 2)) := by fun_prop
  have hscale := intervalIntegral.integral_comp_mul_deriv (a := (-1 : ℝ)) (b := 1)
    (f := fun v : ℝ => 2 * v) (f' := fun _ : ℝ => (2 : ℝ))
    (g := fun u : ℝ => Real.sqrt (4 - u ^ 2)) hderiv h'cont hg
  have hscale' : (∫ v in (-1 : ℝ)..1, Real.sqrt (4 - (2 * v) ^ 2) * 2)
      = ∫ u in (-2 : ℝ)..2, Real.sqrt (4 - u ^ 2) := by
    simpa using hscale
  have h4 : (∫ v in (-1 : ℝ)..1, Real.sqrt (4 - (2 * v) ^ 2) * 2)
      = ∫ v in (-1 : ℝ)..1, 4 * Real.sqrt (1 - v ^ 2) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    have hv2 : v ^ 2 ≤ 1 := by
      have h1 : v ≤ 1 := hv.2
      have h2 : -1 ≤ v := hv.1
      nlinarith [sq_nonneg (v - 1), sq_nonneg (v + 1)]
    have hnonneg : 0 ≤ 1 - v ^ 2 := by linarith
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
      norm_num
    have hsqrt : Real.sqrt (4 - (2 * v) ^ 2) = 2 * Real.sqrt (1 - v ^ 2) := by
      rw [show 4 - (2 * v) ^ 2 = 4 * (1 - v ^ 2) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
    change Real.sqrt (4 - (2 * v) ^ 2) * 2 = 4 * Real.sqrt (1 - v ^ 2)
    rw [hsqrt]
    ring
  have h4val : (∫ v in (-1 : ℝ)..1, 4 * Real.sqrt (1 - v ^ 2)) = 2 * Real.pi := by
    rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
    ring
  rw [← hscale', h4, h4val]

theorem p2_1 : p2_1_stmt := by
  unfold p2_1_stmt
  have hint1 : IntervalIntegrable (fun x : ℝ => Real.sqrt (1 - (x - 1) ^ 2))
      volume (0 : ℝ) 2 := continuous_g1.intervalIntegrable 0 2
  have hint2 : IntervalIntegrable (fun x : ℝ => -Real.sqrt (4 - (x - 4) ^ 2))
      volume (2 : ℝ) 6 := continuous_g2.intervalIntegrable 2 6
  have hint1' : IntervalIntegrable f21 volume (0 : ℝ) 2 := by
    refine hint1.congr_uIoo ?_
    intro x hx
    rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    have hxle : x ≤ 2 := le_of_lt hx.2
    simp [f21, hxle]
  have hint2' : IntervalIntegrable f21 volume (2 : ℝ) 6 := by
    refine hint2.congr_uIoo ?_
    intro x hx
    rw [Set.uIoo_of_le (by norm_num : (2 : ℝ) ≤ 6)] at hx
    have hxngt : ¬ x ≤ 2 := by linarith [hx.1]
    simp [f21, hxngt]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1' hint2'
  have hI1 : (∫ x in (0 : ℝ)..2, f21 x)
      = ∫ x in (0 : ℝ)..2, Real.sqrt (1 - (x - 1) ^ 2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 2)
    intro x hx
    have hxle : x ≤ 2 := le_of_lt hx.2
    simp [f21, hxle]
  have hI2 : (∫ x in (2 : ℝ)..6, f21 x)
      = ∫ x in (2 : ℝ)..6, -Real.sqrt (4 - (x - 4) ^ 2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (2 : ℝ) ≤ 6)
    intro x hx
    have hxngt : ¬ x ≤ 2 := by linarith [hx.1]
    simp [f21, hxngt]
  have hA : (∫ x in (0 : ℝ)..2, Real.sqrt (1 - (x - 1) ^ 2)) = Real.pi / 2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => Real.sqrt (1 - u ^ 2)) 1]
    norm_num
    exact integral_sqrt_one_sub_sq
  have hB : (∫ x in (2 : ℝ)..6, -Real.sqrt (4 - (x - 4) ^ 2)) = -(2 * Real.pi) := by
    rw [intervalIntegral.integral_neg]
    have hcomp := intervalIntegral.integral_comp_sub_right
      (f := fun u : ℝ => Real.sqrt (4 - u ^ 2)) (a := (2 : ℝ)) (b := 6) (d := 4)
    rw [hcomp]
    norm_num
    rw [integral_disk_two]
  rw [← hsplit, hI1, hI2, hA, hB]
  ring

end

end awesome_exams.ma117.midterm.y2024_fall.p2_1
