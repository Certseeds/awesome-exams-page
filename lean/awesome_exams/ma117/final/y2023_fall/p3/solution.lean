module

public import awesome_exams.ma117.final.y2023_fall.p3.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2023_fall.p3

open MeasureTheory Set
open scoped Interval

public section

theorem p3 : p3_stmt := by
  unfold p3_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold lower3 upper3
    apply max_le (Real.sqrt_nonneg x)
    rcases le_total (x - 2) 0 with hle | hge
    · exact hle.trans (Real.sqrt_nonneg x)
    · have hsq : (x - 2) ^ 2 ≤ x := by nlinarith [hx.1, hx.2]
      calc
        x - 2 = Real.sqrt ((x - 2) ^ 2) := (Real.sqrt_sq hge).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hsq
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  unfold upper3 lower3
  have hsqrt_int : IntervalIntegrable (fun x : ℝ => Real.sqrt x) volume (0 : ℝ) 4 :=
    Real.continuous_sqrt.intervalIntegrable _ _
  have hlow_cont : Continuous (fun x : ℝ => max 0 (x - 2)) := by fun_prop
  have hlow_int : IntervalIntegrable (fun x : ℝ => max 0 (x - 2)) volume (0 : ℝ) 4 :=
    hlow_cont.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hsqrt_int hlow_int]
  have hsqrt_val : (∫ x in (0 : ℝ)..4, Real.sqrt x) = 16 / 3 := by
    have hrewrite : (fun x : ℝ => Real.sqrt x) = fun x : ℝ => x ^ (1 / 2 : ℝ) := by
      funext x
      exact Real.sqrt_eq_rpow x
    rw [hrewrite, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
    norm_num
  have hlow_val : (∫ x in (0 : ℝ)..4, max 0 (x - 2)) = 2 := by
    have hInt1 : IntervalIntegrable (fun x : ℝ => max 0 (x - 2)) volume (0 : ℝ) 2 :=
      hlow_cont.intervalIntegrable _ _
    have hInt2 : IntervalIntegrable (fun x : ℝ => max 0 (x - 2)) volume (2 : ℝ) 4 :=
      hlow_cont.intervalIntegrable _ _
    have h1 : (∫ x in (0 : ℝ)..2, max 0 (x - 2)) = 0 := by
      have hcongr : (∫ x in (0 : ℝ)..2, max 0 (x - 2)) =
          ∫ x in (0 : ℝ)..2, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x ∈ Set.Icc (0 : ℝ) 2 := by
          rw [uIcc_of_le (by norm_num)] at hx
          exact hx
        have hxle : x ≤ 2 := hx'.2
        have hmax : x - 2 ≤ 0 := by linarith
        simp [max_eq_left hmax]
      rw [hcongr]
      simp
    have h2 : (∫ x in (2 : ℝ)..4, max 0 (x - 2)) =
        ∫ x in (2 : ℝ)..4, (x - 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Set.Icc (2 : ℝ) 4 := by
        rw [uIcc_of_le (by norm_num)] at hx
        exact hx
      have hxge : 2 ≤ x := hx'.1
      have hmax : 0 ≤ x - 2 := by linarith
      simp [max_eq_right hmax]
    have hsplit : (∫ x in (0 : ℝ)..2, max 0 (x - 2)) +
        ∫ x in (2 : ℝ)..4, max 0 (x - 2) =
        ∫ x in (0 : ℝ)..4, max 0 (x - 2) :=
      intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
    rw [h1, h2] at hsplit
    have h3 : (∫ x in (2 : ℝ)..4, (x - 2)) = 2 := by
      rw [intervalIntegral.integral_comp_sub_right (f := fun y : ℝ => y) 2]
      rw [integral_id]
      norm_num
    rw [h3] at hsplit
    linarith [hsplit.symm]
  rw [hsqrt_val, hlow_val]
  norm_num

end

end awesome_exams.ma117.final.y2023_fall.p3
