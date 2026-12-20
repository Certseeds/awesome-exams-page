module

public import awesome_exams.ma117.final.y2015_fall.p3.statement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p3

open MeasureTheory

public section

private lemma x_mul_sqrt_eq {x : ℝ} (hx : 0 ≤ x) :
    x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  · rw [Real.sqrt_eq_rpow]
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hxpos,
      Real.rpow_one]

private lemma integral_upper_minus_lower :
    (∫ x in (0 : ℝ)..1, (curveUpper3 x - curveLower3 x)) = 2 / 3 := by
  have hEq : Set.EqOn (fun x : ℝ => curveUpper3 x - curveLower3 x)
      (fun x : ℝ => 2 * x ^ ((1 : ℝ) / 2) - 2 * x ^ 2) (Set.uIcc (0 : ℝ) 1) := by
    intro x _
    simp only [curveUpper3, curveLower3, Real.sqrt_eq_rpow]
  rw [intervalIntegral.integral_congr hEq]
  have hcont1 : Continuous (fun x : ℝ => 2 * x ^ ((1 : ℝ) / 2)) := by
    fun_prop
  have hcont2 : Continuous (fun x : ℝ => 2 * x ^ 2) := by
    fun_prop
  have hA : IntervalIntegrable (fun x : ℝ => 2 * x ^ ((1 : ℝ) / 2))
      volume (0 : ℝ) 1 := hcont1.intervalIntegrable 0 1
  have hB : IntervalIntegrable (fun x : ℝ => 2 * x ^ 2) volume (0 : ℝ) 1 :=
    hcont2.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hA hB]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h1 : (∫ x in (0 : ℝ)..1, x ^ ((1 : ℝ) / 2)) = 2 / 3 := by
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow]
  have h2 : (∫ x in (0 : ℝ)..1, x ^ 2) = 1 / 3 := by
    rw [integral_pow]
    norm_num
  rw [h1, h2]
  norm_num

private lemma integral_x_upper_minus_lower :
    (∫ x in (0 : ℝ)..1, x * (curveUpper3 x - curveLower3 x)) = 3 / 10 := by
  have hEq : Set.EqOn (fun x : ℝ => x * (curveUpper3 x - curveLower3 x))
      (fun x : ℝ => 2 * x ^ ((3 : ℝ) / 2) - 2 * x ^ 3) (Set.uIcc (0 : ℝ) 1) := by
    intro x hx
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
    have hx0 : 0 ≤ x := hxI.1
    have hxs : x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := x_mul_sqrt_eq hx0
    have hx3 : x * x ^ 2 = x ^ 3 := by ring
    change x * (2 * Real.sqrt x - 2 * x ^ 2) = 2 * x ^ ((3 : ℝ) / 2) - 2 * x ^ 3
    calc
      x * (2 * Real.sqrt x - 2 * x ^ 2)
          = 2 * (x * Real.sqrt x) - 2 * (x * x ^ 2) := by ring
      _ = 2 * x ^ ((3 : ℝ) / 2) - 2 * x ^ 3 := by rw [hxs, hx3]
  rw [intervalIntegral.integral_congr hEq]
  have hcont1 : Continuous (fun x : ℝ => 2 * x ^ ((3 : ℝ) / 2)) := by
    fun_prop
  have hcont2 : Continuous (fun x : ℝ => 2 * x ^ 3) := by
    fun_prop
  have hA : IntervalIntegrable (fun x : ℝ => 2 * x ^ ((3 : ℝ) / 2))
      volume (0 : ℝ) 1 := hcont1.intervalIntegrable 0 1
  have hB : IntervalIntegrable (fun x : ℝ => 2 * x ^ 3) volume (0 : ℝ) 1 :=
    hcont2.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hA hB]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h1 : (∫ x in (0 : ℝ)..1, x ^ ((3 : ℝ) / 2)) = 2 / 5 := by
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow]
  have h2 : (∫ x in (0 : ℝ)..1, x ^ 3) = 1 / 4 := by
    rw [integral_pow]
    norm_num
  rw [h1, h2]
  norm_num

theorem p3_region : p3_region_stmt := by
  refine ⟨?_, ?_⟩
  · intro x hx
    constructor
    · intro heq
      dsimp [curveUpper3, curveLower3] at heq
      have hsq_eq : Real.sqrt x = x ^ 2 := by linarith
      have hx4 : x = x ^ 4 := by
        calc
          x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx).symm
          _ = (x ^ 2) ^ 2 := by rw [hsq_eq]
          _ = x ^ 4 := by ring
      have hfac : x * (x - 1) * (x ^ 2 + x + 1) = 0 := by
        linarith [show x * (x - 1) * (x ^ 2 + x + 1) = x ^ 4 - x by ring]
      have hpos : 0 < x ^ 2 + x + 1 := by nlinarith
      have hmul : x * (x - 1) = 0 := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
      rcases mul_eq_zero.mp hmul with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> norm_num [curveUpper3, curveLower3]
  · intro x hx
    dsimp [curveUpper3, curveLower3]
    have hle : x ^ 2 ≤ Real.sqrt x := by
      refine Real.le_sqrt_of_sq_le ?_
      have h1 : 0 ≤ x := hx.1
      have h2 : x ≤ 1 := hx.2
      have hfac : 0 ≤ x * (1 - x) * (x ^ 2 + x + 1) := by
        have hpos : 0 ≤ x ^ 2 + x + 1 := by nlinarith
        exact mul_nonneg (mul_nonneg h1 (by linarith)) hpos
      nlinarith
    linarith

theorem p3_1 : p3_1_stmt := integral_upper_minus_lower

theorem p3_2 : p3_2_stmt := by
  change 2 * Real.pi * (∫ x in (0 : ℝ)..1, x * (curveUpper3 x - curveLower3 x)) =
    3 * Real.pi / 5
  rw [integral_x_upper_minus_lower]
  ring

theorem p3 : p3_stmt := ⟨p3_region, p3_1, p3_2⟩

end

end awesome_exams.ma117.final.y2015_fall.p3
