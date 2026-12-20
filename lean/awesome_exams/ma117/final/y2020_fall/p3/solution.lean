module

public import awesome_exams.ma117.final.y2020_fall.p3.statement

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p3

open MeasureTheory

public section

private lemma hasDerivAt_F31 (x : ℝ) (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => ((y - 1) * Real.log (y - 1) - (y - 1)) / 2)
      (Real.log (Real.sqrt (x - 1))) x := by
  have hx1 : x - 1 ≠ 0 := by linarith
  have hpos : 0 < x - 1 := by linarith
  have hlin : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
    simpa using (hasDerivAt_id x).sub_const 1
  have hlog : HasDerivAt (fun y : ℝ => Real.log (y - 1)) ((x - 1)⁻¹) x := by
    have h := hlin.log hx1
    simpa [one_div] using h
  have hprod : HasDerivAt (fun y : ℝ => (y - 1) * Real.log (y - 1))
      (Real.log (x - 1) + (x - 1) * (x - 1)⁻¹) x := by
    have h := hlin.mul hlog
    convert h using 1
    ring
  have hnum : HasDerivAt (fun y : ℝ => (y - 1) * Real.log (y - 1) - (y - 1))
      (Real.log (x - 1)) x := by
    have h := hprod.sub hlin
    convert h using 1
    rw [mul_inv_cancel₀ hx1]
    ring
  have h := hnum.div_const 2
  convert h using 1
  rw [Real.log_sqrt hpos.le]

private lemma hasDerivAt_F32 (y : ℝ) :
    HasDerivAt (fun z : ℝ => 16 * z - 4 * Real.exp (2 * z) + (1 / 4 : ℝ) * Real.exp (4 * z))
      ((4 - Real.exp (2 * y)) ^ 2) y := by
  have hexp2 : HasDerivAt (fun z : ℝ => Real.exp (2 * z))
      (Real.exp (2 * y) * 2) y := by
    have hlin : HasDerivAt (fun z : ℝ => 2 * z) 2 y := by
      simpa using (hasDerivAt_id y).const_mul 2
    exact hlin.exp
  have hexp4 : HasDerivAt (fun z : ℝ => Real.exp (4 * z))
      (Real.exp (4 * y) * 4) y := by
    have hlin : HasDerivAt (fun z : ℝ => 4 * z) 4 y := by
      simpa using (hasDerivAt_id y).const_mul 4
    exact hlin.exp
  have hlin : HasDerivAt (fun z : ℝ => 16 * z) 16 y := by
    simpa using (hasDerivAt_id y).const_mul 16
  have h1 : HasDerivAt (fun z : ℝ => (1 / 4 : ℝ) * Real.exp (4 * z))
      ((1 / 4 : ℝ) * (Real.exp (4 * y) * 4)) y := by
    simpa using hexp4.const_mul (1 / 4 : ℝ)
  have h2 : HasDerivAt (fun z : ℝ => 16 * z - 4 * Real.exp (2 * z))
      (16 - 4 * (Real.exp (2 * y) * 2)) y := by
    have h := hlin.sub (hexp2.const_mul 4)
    convert h using 1
  have h := h2.add h1
  have hval : 16 - 4 * (Real.exp (2 * y) * 2) + (1 / 4 : ℝ) * (Real.exp (4 * y) * 4) =
      (4 - Real.exp (2 * y)) ^ 2 := by
    have he : Real.exp (4 * y) = Real.exp (2 * y) ^ 2 := by
      have harg : (4 : ℝ) * y = (2 : ℕ) * (2 * y) := by push_cast; ring
      rw [harg]
      exact Real.exp_nat_mul (2 * y) 2
    rw [he]
    ring
  convert h using 1
  exact hval.symm

theorem p3_region : p3_region_stmt := by
  unfold p3_region_stmt
  have hcurve_eq : ∀ x : ℝ, 1 < x → curve3 x = Real.log (x - 1) / 2 := by
    intro x hx
    unfold curve3
    exact Real.log_sqrt (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [hcurve_eq x hx]
    constructor
    · intro h0
      have hlog0 : Real.log (x - 1) = 0 := by linarith
      have hexp := congrArg Real.exp hlog0
      rw [Real.exp_log (by linarith : 0 < x - 1), Real.exp_zero] at hexp
      linarith
    · rintro rfl
      norm_num
  · intro x y
    unfold regionD
    constructor
    · rintro ⟨hx1, hx5, hy0, hyc⟩
      have hlog_nonneg : 0 ≤ Real.log (x - 1) := by
        rw [hcurve_eq x hx1] at hyc
        linarith
      have hx2 : 2 ≤ x := by
        have h1 : (1 : ℝ) ≤ x - 1 := by
          have := Real.exp_le_exp.mpr hlog_nonneg
          rwa [Real.exp_zero, Real.exp_log (by linarith : 0 < x - 1)] at this
        linarith
      exact ⟨hx2, hx5, hy0, hyc⟩
    · rintro ⟨hx2, hx5, hy0, hyc⟩
      exact ⟨by linarith, hx5, hy0, hyc⟩
  · intro x y
    unfold regionD
    constructor
    · rintro ⟨hx1, hx5, hy0, hyc⟩
      rw [hcurve_eq x hx1] at hyc
      have h2y_le : 2 * y ≤ Real.log (x - 1) := by linarith
      have hexp_le : Real.exp (2 * y) ≤ x - 1 := by
        have := Real.exp_le_exp.mpr h2y_le
        rwa [Real.exp_log (by linarith : 0 < x - 1)] at this
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have hlog_le : Real.log (x - 1) ≤ 2 * Real.log 2 := by
        rw [← hlog4]
        exact Real.log_le_log (by linarith : 0 < x - 1) (by linarith)
      exact ⟨hy0, by linarith, by linarith, hx5⟩
    · rintro ⟨hy0, _hy2, hexp_le, hx5⟩
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * y) := by
        simpa [Real.exp_zero] using Real.exp_le_exp.mpr (by linarith : (0 : ℝ) ≤ 2 * y)
      have hx1 : 1 < x := by linarith
      have hlog_ge : 2 * y ≤ Real.log (x - 1) := by
        have := Real.log_le_log (Real.exp_pos (2 * y)) (by linarith : Real.exp (2 * y) ≤ x - 1)
        rwa [Real.log_exp] at this
      refine ⟨hx1, hx5, hy0, ?_⟩
      rw [hcurve_eq x hx1]
      linarith

theorem p3_1 : p3_1_stmt := by
  unfold p3_1_stmt curve3
  have hcontIcc : ContinuousOn (fun x : ℝ => Real.log (Real.sqrt (x - 1))) (Set.Icc (2 : ℝ) 5) := by
    have hsqrt : ContinuousOn (fun x : ℝ => Real.sqrt (x - 1)) (Set.Icc (2 : ℝ) 5) :=
      (Real.continuous_sqrt.comp (by fun_prop : Continuous fun x : ℝ => x - 1)).continuousOn
    apply hsqrt.log
    intro x hx
    exact (Real.sqrt_pos.mpr (by linarith [hx.1])).ne'
  have hint : IntervalIntegrable (fun x : ℝ => Real.log (Real.sqrt (x - 1)))
      volume (2 : ℝ) 5 :=
    hcontIcc.intervalIntegrable_of_Icc (by norm_num)
  have hF : ∀ x ∈ Set.uIcc (2 : ℝ) 5,
      HasDerivAt (fun y : ℝ => ((y - 1) * Real.log (y - 1) - (y - 1)) / 2)
        (Real.log (Real.sqrt (x - 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 5)] at hx
    exact hasDerivAt_F31 x (by linarith [hx.1])
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [hInt]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  norm_num [Real.log_one, h4]
  ring_nf

theorem p3_2 : p3_2_stmt := by
  unfold p3_2_stmt
  have hcont : Continuous (fun y : ℝ => (4 - Real.exp (2 * y)) ^ 2) := by fun_prop
  have hint : IntervalIntegrable (fun y : ℝ => (4 - Real.exp (2 * y)) ^ 2)
      volume (0 : ℝ) (Real.log 2) := hcont.intervalIntegrable _ _
  have hF : ∀ y ∈ Set.uIcc (0 : ℝ) (Real.log 2),
      HasDerivAt (fun z : ℝ => 16 * z - 4 * Real.exp (2 * z) + (1 / 4 : ℝ) * Real.exp (4 * z))
        ((4 - Real.exp (2 * y)) ^ 2) y := fun y _ => hasDerivAt_F32 y
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [hInt]
  have he2 : Real.exp (2 * Real.log 2) = 4 := by
    have harg : (2 : ℝ) * Real.log 2 = (2 : ℕ) * Real.log 2 := by norm_num
    rw [harg]
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have he4 : Real.exp (4 * Real.log 2) = 16 := by
    have harg : (4 : ℝ) * Real.log 2 = (4 : ℕ) * Real.log 2 := by norm_num
    rw [harg]
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  simp [he2, he4]
  norm_num
  ring

theorem p3 : p3_stmt := ⟨p3_region, p3_1, p3_2⟩

end

end awesome_exams.ma117.final.y2020_fall.p3
