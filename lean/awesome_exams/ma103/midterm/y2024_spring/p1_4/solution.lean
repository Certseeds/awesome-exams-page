module

public import awesome_exams.ma103.midterm.y2024_spring.p1_4.statement
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_spring.p1_4

@[expose] public section

theorem p1_4 : p1_4_stmt := by
  have hsum_pos : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < ∑ i : Fin 3, w i * w i := by
    intro w hw
    apply Finset.sum_pos'
    · intro i _; exact mul_self_nonneg (w i)
    · have hex : ∃ i, w i ≠ 0 := by
        by_contra h
        push Not at h
        exact hw (funext h)
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hu hv huv
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 : a * (∑ i : Fin 3, u i * u i) = 0 := by
      have hdot := congrArg (fun w : Fin 3 → ℝ => ∑ i : Fin 3, u i * w i) hab
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hdot
      have heq : (∑ i : Fin 3, u i * (a • u + b • v) i) =
          a * (∑ i : Fin 3, u i * u i) + b * (∑ i : Fin 3, u i * v i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp [mul_add, mul_left_comm]
      rw [heq, huv, mul_zero, add_zero] at hdot
      exact hdot
    have h2 : b * (∑ i : Fin 3, v i * v i) = 0 := by
      have hdot := congrArg (fun w : Fin 3 → ℝ => ∑ i : Fin 3, v i * w i) hab
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hdot
      have heq : (∑ i : Fin 3, v i * (a • u + b • v) i) =
          a * (∑ i : Fin 3, v i * u i) + b * (∑ i : Fin 3, v i * v i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp [mul_add, mul_left_comm]
      have hvu' : (∑ i : Fin 3, v i * u i) = 0 := by
        rw [← huv]
        exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      rw [heq, hvu', mul_zero, zero_add] at hdot
      exact hdot
    exact ⟨(mul_eq_zero.mp h1).resolve_right (ne_of_gt (hsum_pos u hu)),
      (mul_eq_zero.mp h2).resolve_right (ne_of_gt (hsum_pos v hv))⟩
  · intro u v h
    simp only [Fin.sum_univ_three] at h ⊢
    nlinarith
  · intro h
    specialize h ![1, 0, 0] ![0, 1, 0]
    simp [Fin.sum_univ_three] at h
  · intro lam v
    exact smul_eq_zero

end

end awesome_exams.ma103.midterm.y2024_spring.p1_4
