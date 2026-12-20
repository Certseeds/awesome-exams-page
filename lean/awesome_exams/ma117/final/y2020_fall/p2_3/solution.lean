module

public import awesome_exams.ma117.final.y2020_fall.p2_3.statement

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p2_3

open MeasureTheory

public section

private lemma hasDerivAt_F (x : ℝ) :
    HasDerivAt (-Real.cos + fun y : ℝ => (Real.cos y) ^ 3 / 3)
      ((Real.sin x) ^ 3) x := by
  have hcos3 : HasDerivAt (fun y : ℝ => (Real.cos y) ^ 3)
      (3 * (Real.cos x) ^ 2 * (-Real.sin x)) x := by
    have h := (hasDerivAt_pow (𝕜 := ℝ) 3 (Real.cos x)).comp x (Real.hasDerivAt_cos x)
    simpa [Function.comp_def] using h
  have h : HasDerivAt (-Real.cos + fun y : ℝ => (Real.cos y) ^ 3 / 3)
      (-(-Real.sin x) + (3 * (Real.cos x) ^ 2 * (-Real.sin x)) / 3) x := by
    simpa [Pi.add_apply, Pi.neg_apply] using (Real.hasDerivAt_cos x).neg.add (hcos3.div_const 3)
  refine h.congr_deriv ?_
  have hsq := Real.sin_sq_add_cos_sq x
  have h1 : 1 - Real.cos x ^ 2 = (Real.sin x) ^ 2 := by linarith
  calc
    -(-Real.sin x) + (3 * (Real.cos x) ^ 2 * (-Real.sin x)) / 3
        = Real.sin x * (1 - (Real.cos x) ^ 2) := by ring
    _ = Real.sin x * (Real.sin x) ^ 2 := by rw [h1]
    _ = (Real.sin x) ^ 3 := by ring

theorem p2_3 : p2_3_stmt := by
  have hcont : Continuous (fun x : ℝ => (Real.sin x) ^ 3) := by fun_prop
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (-Real.cos + fun y : ℝ => (Real.cos y) ^ 3 / 3)
        ((Real.sin x) ^ 3) x := fun x _ => hasDerivAt_F x
  have hint : IntervalIntegrable (fun x : ℝ => (Real.sin x) ^ 3) volume (0 : ℝ) Real.pi :=
    hcont.intervalIntegrable _ _
  have hInt : (∫ x in (0 : ℝ)..Real.pi, (Real.sin x) ^ 3) = 4 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    norm_num [Pi.add_apply]
  change (∫ x in (0 : ℝ)..Real.pi, (Real.sin x) ^ 3) / Real.pi = 4 / (3 * Real.pi)
  rw [hInt]
  field_simp [Real.pi_ne_zero]

end

end awesome_exams.ma117.final.y2020_fall.p2_3
