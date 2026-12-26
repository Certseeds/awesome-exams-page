module

public import awesome_exams.ma102a.midterm.y2024_spring.p1_4.statement
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2024_spring.p1_4

public section

private lemma q_bounds {a b t : ℝ} (hb : 0 < b) (hba : b < a) :
    b ^ 2 ≤ a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 ∧
      a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 ≤ a ^ 2 := by
  have htrig := Real.sin_sq_add_cos_sq t
  have hsin : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
  have hcos : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
  have hc : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith
  constructor
  · nlinarith [mul_nonneg hc hsin]
  · nlinarith [mul_nonneg hc hcos]

theorem p1_4 : p1_4_stmt := by
  intro a b hb hba
  have ha : 0 < a := lt_trans hb hba
  have hab : 0 < a * b := mul_pos ha hb
  have hb2 : 0 < b ^ 2 := pow_pos hb 2
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  have hbsqrt : Real.sqrt (b ^ 2) = b := Real.sqrt_sq (le_of_lt hb)
  have hasqrt : Real.sqrt (a ^ 2) = a := Real.sqrt_sq (le_of_lt ha)
  constructor
  · intro t _
    obtain ⟨hlo, hhi⟩ := q_bounds (t := t) hb hba
    have hq : 0 < a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 := lt_of_lt_of_le hb2 hlo
    have hs : 0 < Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) :=
      Real.sqrt_pos.mpr hq
    have hslo : b ≤ Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) := by
      have := Real.sqrt_le_sqrt hlo
      rwa [hbsqrt] at this
    have hshi : Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) ≤ a := by
      have := Real.sqrt_le_sqrt hhi
      rwa [hasqrt] at this
    have hpowlo : b ^ 3 ≤ (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2)) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt hb) hslo 3
    have hpowhi : (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2)) ^ 3 ≤ a ^ 3 :=
      pow_le_pow_left₀ (le_of_lt hs) hshi 3
    unfold curv
    constructor
    · have hdiv := div_le_div_of_nonneg_left (le_of_lt hab) (pow_pos hs 3) hpowhi
      have heq : a * b / a ^ 3 = b / a ^ 2 := by field_simp
      rwa [heq] at hdiv
    · have hdiv := div_le_div_of_nonneg_left (le_of_lt hab) (pow_pos hb 3) hpowlo
      have heq : a * b / b ^ 3 = a / b ^ 2 := by field_simp
      rwa [heq] at hdiv
  · constructor
    · refine ⟨Real.pi / 2, ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩, ?_⟩
      unfold curv
      rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
      have hq : a ^ 2 * (1 : ℝ) ^ 2 + b ^ 2 * (0 : ℝ) ^ 2 = a ^ 2 := by ring
      rw [hq, hasqrt]
      field_simp
    · refine ⟨0, ⟨le_refl 0, by nlinarith [Real.pi_pos]⟩, ?_⟩
      unfold curv
      rw [Real.sin_zero, Real.cos_zero]
      have hq : a ^ 2 * (0 : ℝ) ^ 2 + b ^ 2 * (1 : ℝ) ^ 2 = b ^ 2 := by ring
      rw [hq, hbsqrt]
      field_simp

end

end awesome_exams.ma102a.midterm.y2024_spring.p1_4
