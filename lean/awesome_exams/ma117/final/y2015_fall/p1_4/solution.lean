module

public import awesome_exams.ma117.final.y2015_fall.p1_4.statement

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p1_4

public section

private lemma hasDerivAt_curve14 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt curve14 (Real.log x + 1) x := by
  have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx
  have hm := h1.mul h2
  have heq : (fun y : ℝ => y) * Real.log = curve14 := by
    funext y; rfl
  have hderiv : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by
    rw [mul_inv_cancel₀ hx]
    ring
  rw [← hderiv, ← heq]
  exact hm

theorem p1_4 : p1_4_stmt := by
  have hder1 : deriv curve14 1 = 1 := by
    have h := hasDerivAt_curve14 (by norm_num : (1 : ℝ) ≠ 0)
    rw [Real.log_one, zero_add] at h
    exact h.deriv
  refine ⟨hder1, ?_, ?_⟩
  · funext x
    simp [tangentLine14, curve14, hder1, Real.log_one]
  · intro x₀ hx₀ hder
    have h := hasDerivAt_curve14 (ne_of_gt hx₀)
    have hlog : Real.log x₀ + 1 = 1 := by
      rw [← h.deriv, hder]
    have hlog0 : Real.log x₀ = 0 := by linarith
    exact Real.eq_one_of_pos_of_log_eq_zero hx₀ hlog0

end

end awesome_exams.ma117.final.y2015_fall.p1_4
