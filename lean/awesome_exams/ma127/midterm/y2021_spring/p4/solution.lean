module

public import awesome_exams.ma127.midterm.y2021_spring.p4.statement
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p4

@[expose] public section

open Filter MeasureTheory
open scoped Topology Interval

private lemma hasDerivAt_f4 : HasDerivAt f4 1 0 := by
  have hcont : Continuous (fun x : ℝ => Real.cos (x ^ 2)) := by fun_prop
  have hint : IntervalIntegrable (fun x : ℝ => Real.cos (x ^ 2)) volume 0 0 :=
    hcont.intervalIntegrable 0 0
  have hmeas : StronglyMeasurableAtFilter (fun x : ℝ => Real.cos (x ^ 2)) (𝓝 0) volume :=
    hcont.stronglyMeasurableAtFilter volume (𝓝 0)
  have hb : ContinuousAt (fun x : ℝ => Real.cos (x ^ 2)) 0 := hcont.continuousAt
  have h := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := (0 : ℝ))
    hint hmeas hb
  convert h using 1
  · rfl
  · norm_num

private lemma hasDerivAt_g4 : HasDerivAt g4 (-1) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
  have h2 : HasDerivAt Real.cos (-Real.sin 0) 0 := Real.hasDerivAt_cos 0
  have h := h1.mul h2
  convert h using 1
  · rfl
  · simp [Real.cos_zero, Real.sin_zero]

private lemma h4_eventuallyEq : h4 =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => -Real.log (1 - t) := by
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
    with t ht
  have habs : |t| < 1 := abs_lt.mpr ht
  have hs : HasSum (fun n : ℕ => t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - t)) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one habs
  simpa [h4] using hs.tsum_eq

private lemma hasDerivAt_h4 : HasDerivAt h4 1 0 := by
  have hlin : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1) 0 := by
    have hcomp := (Real.hasDerivAt_log (x := (1 : ℝ) - 0) (by norm_num)).comp (0 : ℝ) hlin
    convert hcomp using 1
    · funext t
      rfl
    · norm_num
  have hneg : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) 1 0 := by
    convert hlog.neg using 1
    simp
  convert (hneg.congr_of_eventuallyEq h4_eventuallyEq) using 1

/-- 第 4-1 题。 -/
theorem p4_1 : p4_1_stmt := by
  exact ⟨hasDerivAt_f4, hasDerivAt_g4, hasDerivAt_h4⟩

/-- 第 4-2 题。 -/
theorem p4_2 : p4_2_stmt := by
  have hpi := (hasDerivAt_pi (φ := r4) (φ' := ![1, -1, 1]) (x := (0 : ℝ))).mpr ?_
  · exact hpi.deriv
  intro i
  fin_cases i
  · convert hasDerivAt_f4 using 1
    · simp [r4]
    · simp
  · convert hasDerivAt_g4 using 1
    · simp [r4]
    · simp
  · convert hasDerivAt_h4 using 1
    · simp [r4]
    · simp

end

end awesome_exams.ma127.midterm.y2021_spring.p4
