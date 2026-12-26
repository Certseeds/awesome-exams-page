module

public import awesome_exams.ma102a.midterm.y2024_spring.p6.statement
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2024_spring.p6

public section

private lemma eq_of_sq_eq_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ^ 2 = y ^ 2) : x = y := by
  nlinarith

theorem p6 : p6_stmt := by
  intro a b c
  constructor
  · rintro ⟨ha, hb, hc, hsum, hS⟩
    have e1 : (2 * 1 / a ^ 2) * ((2 : ℝ) - 1) +
        (2 * 1 / b ^ 2) * (-1 - 1) +
        (2 * 2 / c ^ 2) * ((2 : ℝ) - 2) = 0 := by
      have hmem : ((2, -1, 2) : ℝ × ℝ × ℝ) ∈
          {p : ℝ × ℝ × ℝ | 4 * p.1 + 2 * p.2.1 + 3 * p.2.2 = 12} := by
        norm_num
      rw [← hS] at hmem
      exact hmem
    have e2 : (2 * 1 / a ^ 2) * ((1 : ℝ) - 1) +
        (2 * 1 / b ^ 2) * (-2 - 1) +
        (2 * 2 / c ^ 2) * ((4 : ℝ) - 2) = 0 := by
      have hmem : ((1, -2, 4) : ℝ × ℝ × ℝ) ∈
          {p : ℝ × ℝ × ℝ | 4 * p.1 + 2 * p.2.1 + 3 * p.2.2 = 12} := by
        norm_num
      rw [← hS] at hmem
      exact hmem
    have hsum' : 1 / a ^ 2 + 1 / b ^ 2 + 4 / c ^ 2 = 1 := by
      convert hsum using 1
      ring
    have e1' : 2 / a ^ 2 - 4 / b ^ 2 = 0 := by
      convert e1 using 1
      ring
    have e2' : -6 / b ^ 2 + 8 / c ^ 2 = 0 := by
      convert e2 using 1
      ring
    simp only [div_eq_mul_inv] at hsum' e1' e2'
    have ha2 : (a ^ 2)⁻¹ = 1 / 3 := by linarith
    have hb2 : (b ^ 2)⁻¹ = 1 / 6 := by linarith
    have hc2 : (c ^ 2)⁻¹ = 1 / 8 := by linarith
    rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, inv_inj] at ha2
    rw [show (1 / 6 : ℝ) = (6 : ℝ)⁻¹ by norm_num, inv_inj] at hb2
    rw [show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num, inv_inj] at hc2
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    refine ⟨eq_of_sq_eq_sq ha (by positivity) (by rw [ha2, h3]), ?_⟩
    refine ⟨eq_of_sq_eq_sq hb (by positivity) (by rw [hb2, h6]), ?_⟩
    exact eq_of_sq_eq_sq hc (by positivity) (by rw [hc2, h8])
  · rintro ⟨rfl, rfl, rfl⟩
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    refine ⟨by positivity, by positivity, by positivity, ?_, ?_⟩
    · rw [h3, h6, h8]
      norm_num
    · ext p
      simp only [Set.mem_ofPred_eq]
      rw [h3, h6, h8]
      constructor <;> intro h <;> linarith

end

end awesome_exams.ma102a.midterm.y2024_spring.p6
