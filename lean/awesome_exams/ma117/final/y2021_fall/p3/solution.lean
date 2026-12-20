module

public import awesome_exams.ma117.final.y2021_fall.p3.statement
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p3

open MeasureTheory

public section

private lemma curve3_hasDerivAt (y : ℝ) (hy : 0 < y) :
    HasDerivAt curve3 (1 / Real.sqrt y) y := by
  have hmul := (Real.hasDerivAt_sqrt hy.ne').const_mul 2
  unfold curve3
  convert hmul using 1
  have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  field_simp [hsy]

private lemma arcElem_eq (y : ℝ) (hy : 0 < y) :
    arcElem3 y = Real.sqrt (y + 1) / Real.sqrt y := by
  have hy0 : 0 ≤ y := le_of_lt hy
  have hsy : Real.sqrt y ≠ 0 := by
    rw [Real.sqrt_ne_zero hy0]
    exact hy.ne'
  have hy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0
  have hsub : 1 + (1 / Real.sqrt y) ^ 2 = (y + 1) / y := by
    field_simp [hsy, hy.ne']
    nlinarith [hy2]
  unfold arcElem3
  rw [(curve3_hasDerivAt y hy).deriv, hsub]
  exact Real.sqrt_div' (y + 1) hy0

private lemma integrand_eq (y : ℝ) (hy : 0 < y) :
    2 * Real.pi * radius3 y * arcElem3 y = 4 * Real.pi * Real.sqrt (y + 1) := by
  have hy0 : 0 ≤ y := le_of_lt hy
  have hsy : Real.sqrt y ≠ 0 := by
    rw [Real.sqrt_ne_zero hy0]
    exact hy.ne'
  unfold radius3
  rw [arcElem_eq y hy]
  field_simp [hsy]
  ring

private lemma sqrt_add_one_deriv (y : ℝ) (hy : -1 < y) :
    HasDerivAt (fun z : ℝ => Real.sqrt (z + 1)) (1 / (2 * Real.sqrt (y + 1))) y := by
  have h1 : HasDerivAt (fun z : ℝ => z + 1) 1 y := (hasDerivAt_id y).add_const 1
  have hpos : y + 1 ≠ 0 := by linarith
  have h := h1.sqrt hpos
  convert h using 1

private lemma antideriv_deriv (y : ℝ) (hy : -1 < y) :
    HasDerivAt (fun z : ℝ => (2 / 3 : ℝ) * ((z + 1) * Real.sqrt (z + 1)))
      (Real.sqrt (y + 1)) y := by
  have h1 : HasDerivAt (fun z : ℝ => z + 1) 1 y := (hasDerivAt_id y).add_const 1
  have hsq := sqrt_add_one_deriv y hy
  have hmul := h1.mul hsq
  have hconst := hmul.const_mul (2 / 3 : ℝ)
  convert hconst using 1
  have hy0 : 0 ≤ y + 1 := by linarith
  have hsy : Real.sqrt (y + 1) ≠ 0 := by
    rw [Real.sqrt_ne_zero hy0]
    linarith
  have hsq2 : Real.sqrt (y + 1) ^ 2 = y + 1 := Real.sq_sqrt hy0
  field_simp [hsy]
  nlinarith [hsq2]

theorem p3 : p3_stmt := by
  unfold p3_stmt
  refine ⟨?_, ?_⟩
  · intro y hy
    unfold curve3
    refine ⟨?_, by positivity⟩
    rw [mul_pow, Real.sq_sqrt hy]
    ring
  · rw [intervalIntegral.integral_congr
      (f := fun y : ℝ => 2 * Real.pi * radius3 y * arcElem3 y)
      (g := fun y : ℝ => 4 * Real.pi * Real.sqrt (y + 1)) (by
        intro y hxy
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hxy
        exact integrand_eq y (by linarith [hxy.1]))]
    rw [intervalIntegral.integral_const_mul]
    have hderiv : ∀ y ∈ Set.uIcc (1 : ℝ) 3,
        HasDerivAt (fun z : ℝ => (2 / 3 : ℝ) * ((z + 1) * Real.sqrt (z + 1)))
          (Real.sqrt (y + 1)) y := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hy
      exact antideriv_deriv y (by linarith [hy.1])
    have hint : IntervalIntegrable (fun y : ℝ => Real.sqrt (y + 1)) volume 1 3 := by
      have hc : Continuous (fun y : ℝ => Real.sqrt (y + 1)) := by fun_prop
      exact hc.intervalIntegrable 1 3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    rw [show (3 : ℝ) + 1 = 4 by norm_num, h4]
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    ring

end

end awesome_exams.ma117.final.y2021_fall.p3
