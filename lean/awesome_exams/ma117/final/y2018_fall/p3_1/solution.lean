module

public import awesome_exams.ma117.final.y2018_fall.p3_1.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p3_1

open MeasureTheory
open scoped Interval

public section

private lemma integral_odd_symmetric_zero (g : ℝ → ℝ) (r : ℝ)
    (hg : ∀ x : ℝ, g (-x) = -g x) :
    ∫ x in (-r)..r, g x = 0 := by
  have h1 : ∫ x in (-r)..r, g (-x) = ∫ x in (-r)..r, g x := by
    rw [intervalIntegral.integral_comp_neg]
    simp
  have h2 : ∫ x in (-r)..r, g (-x) = -∫ x in (-r)..r, g x := by
    have heq : (fun x : ℝ => g (-x)) = fun x : ℝ => -g x := by
      ext x
      exact hg x
    rw [heq, intervalIntegral.integral_neg]
  have hzero : ∫ x in (-r)..r, g x = -∫ x in (-r)..r, g x := h1.symm.trans h2
  linarith

theorem p3_1 : p3_1_stmt := by
  have ha : a = 0 := by
    unfold a
    apply integral_odd_symmetric_zero (fun x : ℝ =>
      (Real.sin x / (1 + x ^ 2)) * Real.cos x ^ 4) (Real.pi / 2)
    intro x
    simp only [Real.sin_neg, Real.cos_neg]
    ring
  have hsin3 : ∫ x in (-(Real.pi / 2))..(Real.pi / 2), Real.sin x ^ 3 = 0 := by
    apply integral_odd_symmetric_zero (fun x : ℝ => Real.sin x ^ 3) (Real.pi / 2)
    intro x
    simp only [Real.sin_neg]
    ring
  have hcosint_pos : 0 < ∫ x in (-(Real.pi / 2))..(Real.pi / 2), Real.cos x ^ 4 := by
    apply intervalIntegral.integral_pos
    · linarith [Real.pi_pos]
    · fun_prop
    · intro x _
      positivity
    · refine ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
      simp
  have hsin3_cont : Continuous fun x : ℝ => Real.sin x ^ 3 := by fun_prop
  have hcos4_cont : Continuous fun x : ℝ => Real.cos x ^ 4 := by fun_prop
  have hx2sin3_cont : Continuous fun x : ℝ => x ^ 2 * Real.sin x ^ 3 := by fun_prop
  have hb_eq : b = ∫ x in (-(Real.pi / 2))..(Real.pi / 2), Real.cos x ^ 4 := by
    unfold b
    rw [intervalIntegral.integral_add
      (hsin3_cont.intervalIntegrable _ _) (hcos4_cont.intervalIntegrable _ _)]
    rw [hsin3]
    ring
  have hx2sin3 : ∫ x in (-(Real.pi / 2))..(Real.pi / 2), x ^ 2 * Real.sin x ^ 3 = 0 := by
    apply integral_odd_symmetric_zero (fun x : ℝ => x ^ 2 * Real.sin x ^ 3) (Real.pi / 2)
    intro x
    simp only [Real.sin_neg]
    ring
  have hc_eq : c = -(∫ x in (-(Real.pi / 2))..(Real.pi / 2), Real.cos x ^ 4) := by
    unfold c
    rw [intervalIntegral.integral_sub
      (hx2sin3_cont.intervalIntegrable _ _) (hcos4_cont.intervalIntegrable _ _)]
    rw [hx2sin3]
    ring
  have hbpos : 0 < b := by
    rw [hb_eq]
    exact hcosint_pos
  have hcneg : c < 0 := by
    rw [hc_eq]
    linarith
  constructor
  · rw [ha]
    exact hcneg
  · rw [ha]
    exact hbpos

end

end awesome_exams.ma117.final.y2018_fall.p3_1
