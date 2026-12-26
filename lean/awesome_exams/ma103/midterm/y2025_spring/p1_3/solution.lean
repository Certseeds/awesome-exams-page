module

public import awesome_exams.ma103.midterm.y2025_spring.p1_3.statement
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2025_spring.p1_3

public section

theorem p1_3 : p1_3_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hu hv huv
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hcoord : ∀ j : Fin 4, g 0 * u j + g 1 * v j = 0 := by
      intro j
      have hj := congrFun hg j
      simpa [Fin.sum_univ_two] using hj
    have hpos_u : 0 < ∑ j : Fin 4, u j ^ 2 := by
      obtain ⟨j0, hj0⟩ : ∃ j, u j ≠ 0 := by
        by_contra h
        push Not at h
        exact hu (funext h)
      apply Finset.sum_pos'
      · intro j _; positivity
      · exact ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hj0⟩
    have hpos_v : 0 < ∑ j : Fin 4, v j ^ 2 := by
      obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext h)
      apply Finset.sum_pos'
      · intro j _; positivity
      · exact ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hj0⟩
    have hzero_u : ∑ j : Fin 4, (g 0 * u j) * (g 0 * u j + g 1 * v j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hcoord j, mul_zero]
    have hexp_u : ∑ j : Fin 4, (g 0 * u j) * (g 0 * u j + g 1 * v j) =
        (g 0) ^ 2 * (∑ j : Fin 4, u j ^ 2) + (g 0 * g 1) * (∑ j : Fin 4, u j * v j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hexp_u, huv] at hzero_u
    have hg0sq : (g 0) ^ 2 = 0 := by
      simp only [mul_zero, add_zero] at hzero_u
      exact (mul_eq_zero.mp hzero_u).resolve_right (ne_of_gt hpos_u)
    have hg0 : g 0 = 0 := by
      rw [pow_two] at hg0sq
      exact mul_self_eq_zero.mp hg0sq
    have hzero_v : ∑ j : Fin 4, (g 1 * v j) * (g 0 * u j + g 1 * v j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hcoord j, mul_zero]
    have hexp_v : ∑ j : Fin 4, (g 1 * v j) * (g 0 * u j + g 1 * v j) =
        (g 0 * g 1) * (∑ j : Fin 4, u j * v j) + (g 1) ^ 2 * (∑ j : Fin 4, v j ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hexp_v, huv] at hzero_v
    have hg1sq : (g 1) ^ 2 = 0 := by
      simp only [mul_zero, zero_add] at hzero_v
      exact (mul_eq_zero.mp hzero_v).resolve_right (ne_of_gt hpos_v)
    have hg1 : g 1 = 0 := by
      rw [pow_two] at hg1sq
      exact mul_self_eq_zero.mp hg1sq
    fin_cases i
    · exact hg0
    · exact hg1
  · intro u v
    calc
      (∑ i : Fin 4, (u i + v i) ^ 2) + (∑ i : Fin 4, (u i - v i) ^ 2)
          = ∑ i : Fin 4, ((u i + v i) ^ 2 + (u i - v i) ^ 2) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin 4, (2 * u i ^ 2 + 2 * v i ^ 2) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = 2 * ((∑ i : Fin 4, u i ^ 2) + (∑ i : Fin 4, v i ^ 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
  · intro lam u
    exact smul_eq_zero
  · intro hall
    have h := hall ![1, 0, 0, 0] ![0, 1, 0, 0] (by norm_num [Fin.sum_univ_four])
    rcases h with h | h
    · have h0 := congrFun h 0
      norm_num at h0
    · have h1 := congrFun h 1
      norm_num at h1

end

end awesome_exams.ma103.midterm.y2025_spring.p1_3
