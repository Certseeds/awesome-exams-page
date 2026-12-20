module

public import awesome_exams.ma117.final.y2019_fall.p10.statement
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p10

open MeasureTheory
open scoped Interval

public section

theorem p10 : p10_stmt := by
  refine ⟨by norm_num [tankVolume], ?_, ?_⟩
  · constructor
    · norm_num [saltSolution]
    · intro t ht
      have htpos : 100 + t ≠ 0 := by linarith [ht.1]
      have hnum : HasDerivAt (fun s : ℝ => s ^ 2 / 2 + 100 * s) (t + 100) t := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have h := (hasDerivAt_pow 2 t).div_const 2
          convert h using 1; norm_num
        have h2 : HasDerivAt (fun s : ℝ => 100 * s) 100 t := by
          have h := (hasDerivAt_id t).const_mul (100 : ℝ)
          simpa using h
        exact h1.add h2
      have hden : HasDerivAt (fun s : ℝ => 100 + s) 1 t := by
        have h := (hasDerivAt_id t).const_add (100 : ℝ)
        simpa using h
      have hdiv := hnum.div hden htpos
      change HasDerivAt (fun s : ℝ => (s ^ 2 / 2 + 100 * s) / (100 + s))
        ((0.0625 : ℝ) * 16 - 8 / tankVolume t * saltSolution t) t
      convert hdiv using 1
      simp only [tankVolume, saltSolution]
      rw [show 800 + 8 * t = 8 * (100 + t) by ring]
      field_simp [htpos]
      norm_num
      ring
  · intro y hy
    obtain ⟨hy0, hyderiv⟩ := hy
    let z : ℝ → ℝ := fun t => (100 + t) * y t
    have hz_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 100, HasDerivAt z (100 + t) t := by
      intro t ht
      have htI : t ∈ Set.Icc (0 : ℝ) 100 := by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        exact ht
      have hlin : HasDerivAt (fun s : ℝ => 100 + s) 1 t := by
        have h := (hasDerivAt_id t).const_add (100 : ℝ)
        simpa using h
      have hyd := hyderiv t htI
      have hprod := hlin.mul hyd
      convert hprod using 1
      have htpos : 100 + t ≠ 0 := by linarith [htI.1]
      simp only [tankVolume]
      rw [show 800 + 8 * t = 8 * (100 + t) by ring]
      field_simp [htpos]
      norm_num
      ring
    have hint : IntervalIntegrable (fun t : ℝ => 100 + t) volume (0 : ℝ) 100 :=
      (continuous_const.add continuous_id).intervalIntegrable _ _
    have hz_int : (∫ t in (0 : ℝ)..(100 : ℝ), (100 + t)) = z 100 - z 0 := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hz_deriv hint
    have hintval : (∫ t in (0 : ℝ)..(100 : ℝ), (100 + t)) = 15000 := by
      have hpoly : ∀ t ∈ Set.uIcc (0 : ℝ) 100,
          HasDerivAt (fun s : ℝ => 100 * s + s ^ 2 / 2) (100 + t) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => 100 * s) 100 t := by
          have h := (hasDerivAt_id t).const_mul (100 : ℝ)
          simpa using h
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have h := (hasDerivAt_pow 2 t).div_const 2
          convert h using 1; norm_num
        have hsum := h1.add h2
        convert hsum using 1
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hpoly hint
      have hF : (fun s : ℝ => 100 * s + s ^ 2 / 2) 100 -
          (fun s : ℝ => 100 * s + s ^ 2 / 2) 0 = 15000 := by norm_num
      rw [this, hF]
    have hz0 : z 0 = 0 := by simp [z, hy0]
    have hz100 : z 100 = 200 * y 100 := by
      simp only [z]
      norm_num
    rw [hintval, hz100, hz0] at hz_int
    linarith

end

end awesome_exams.ma117.final.y2019_fall.p10
