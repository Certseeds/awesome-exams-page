module

public import awesome_exams.ma127.final.y2020_spring.p3_3.statement

import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p3_3

public section

theorem p3_3 : p3_3_stmt := by
  intro A B C D
  constructor
  · rintro ⟨hnz, hline, hpar⟩
    have h0 := hline 0
    have h1 := hline 1
    have hcoef : 2 * A + B - C = 0 := by
      simp only [mul_zero, neg_zero, mul_one] at h0 h1
      linarith
    have hA : A = 0 := by linarith
    have hBC : B = C := by linarith
    have hD : D = 3 * B := by
      rw [hA] at h0
      linarith
    have hB0 : B ≠ 0 := by
      intro hB
      rw [hA] at hnz
      have hC : C = 0 := by rw [← hBC]; exact hB
      rw [hC] at hnz
      simp only [ne_eq, not_true_eq_false, or_false, false_or] at hnz
      exact hnz hB
    refine ⟨B, hB0, hA, rfl, hBC.symm, hD⟩
  · rintro ⟨k, hk, rfl, rfl, hC, hD⟩
    refine ⟨Or.inr (Or.inl hk), ?_, ?_⟩
    · intro t
      rw [hC, hD]
      ring
    · rw [hC]
      ring

end

end awesome_exams.ma127.final.y2020_spring.p3_3
