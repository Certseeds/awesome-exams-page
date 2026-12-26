module

public import awesome_exams.ma102a.midterm.y2024_spring.p1_3.statement
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.RealSqrt

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2024_spring.p1_3

public section

private lemma sqrt_integrand_eq {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt ((2 * t) ^ 2 + (3 * t ^ 2) ^ 2) = t * Real.sqrt (9 * t ^ 2 + 4) := by
  have heq : (2 * t) ^ 2 + (3 * t ^ 2) ^ 2 = t ^ 2 * (9 * t ^ 2 + 4) := by ring
  rw [heq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

private lemma hasDerivAt_antideriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => (1 / 27) * (Real.sqrt (9 * s ^ 2 + 4)) ^ 3)
      (t * Real.sqrt (9 * t ^ 2 + 4)) t := by
  have hpos : 0 < 9 * t ^ 2 + 4 := by nlinarith [sq_nonneg t]
  have hspos : 0 < Real.sqrt (9 * t ^ 2 + 4) := Real.sqrt_pos.mpr hpos
  have hinner : HasDerivAt (fun s : ℝ => 9 * s ^ 2 + 4) (18 * t) t := by
    convert (((hasDerivAt_pow 2 t).const_mul 9).add_const 4) using 1
    ring
  have hsqrt := hinner.sqrt (ne_of_gt hpos)
  have hpow := hsqrt.pow 3
  have hmul := hpow.const_mul (1 / 27)
  have hfun : (fun y => 1 / 27 * ((fun y => Real.sqrt (9 * y ^ 2 + 4)) ^ 3) y) =
      fun s : ℝ => (1 / 27) * (Real.sqrt (9 * s ^ 2 + 4)) ^ 3 := by
    ext s
    rfl
  rw [hfun] at hmul
  convert hmul using 1
  norm_num
  field_simp [ne_of_gt hspos]
  ring

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt
  have hcongr : ∫ t in (0 : ℝ)..1, Real.sqrt ((2 * t) ^ 2 + (3 * t ^ 2) ^ 2) =
      ∫ t in (0 : ℝ)..1, t * Real.sqrt (9 * t ^ 2 + 4) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact sqrt_integrand_eq ht.1
  rw [hcongr]
  have hint : IntervalIntegrable (fun t : ℝ => t * Real.sqrt (9 * t ^ 2 + 4))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ Set.uIcc (0 : ℝ) 1) => hasDerivAt_antideriv t) hint
  rw [hval]
  have h4 : Real.sqrt (9 * (0 : ℝ) ^ 2 + 4) = 2 := by norm_num
  have h13 : (Real.sqrt (9 * (1 : ℝ) ^ 2 + 4)) ^ 3 = 13 * Real.sqrt 13 := by
    have h1 : (9 : ℝ) * 1 ^ 2 + 4 = 13 := by norm_num
    rw [h1]
    have hsq : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    calc (Real.sqrt 13) ^ 3 = (Real.sqrt 13) ^ 2 * Real.sqrt 13 := by ring
      _ = 13 * Real.sqrt 13 := by rw [hsq]
  rw [h4, h13]
  norm_num
  ring

end

end awesome_exams.ma102a.midterm.y2024_spring.p1_3
