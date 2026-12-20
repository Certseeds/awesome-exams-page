module

public import awesome_exams.ma103.final.y2023_fall.p2_5.statement
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2023_fall.p2_5

open scoped Matrix

public section

private lemma entries_mul_zero {a : ℝ} {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hSB : systemMatrix a * B = 0) (j : Fin 3) :
    B 0 j + 2 * B 1 j - 2 * B 2 j = 0 ∧
      2 * B 0 j - B 1 j + a * B 2 j = 0 ∧
      3 * B 0 j + B 1 j - B 2 j = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrFun (congrFun hSB 0) j
    simp [systemMatrix, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  · have h := congrFun (congrFun hSB 1) j
    simp [systemMatrix, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  · have h := congrFun (congrFun hSB 2) j
    simp [systemMatrix, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith

theorem p2_5 : p2_5_stmt := by
  intro a B hBne hSB
  -- pick a nonzero column of B
  have hcol : ∃ j : Fin 3, (fun i => B i j) ≠ 0 := by
    by_contra h
    push Not at h
    apply hBne
    ext i j
    exact congrFun (h j) i
  obtain ⟨j0, hj0⟩ := hcol
  have hz_ne : B 2 j0 ≠ 0 := by
    intro hz
    have h0 := (entries_mul_zero hSB j0).1
    have h2 := (entries_mul_zero hSB j0).2.2
    rw [hz] at h0 h2
    have hB0 : B 0 j0 = 0 := by linarith
    have hB1 : B 1 j0 = 0 := by linarith
    apply hj0
    funext i
    fin_cases i
    · exact hB0
    · exact hB1
    · exact hz
  -- derive a = 1
  have h0 := (entries_mul_zero hSB j0).1
  have h1 := (entries_mul_zero hSB j0).2.1
  have h2 := (entries_mul_zero hSB j0).2.2
  have hB0j : B 0 j0 = 0 := by linarith
  have hB1j : B 1 j0 = B 2 j0 := by linarith
  have ha_eq : a = 1 := by
    have hprod : (a - 1) * B 2 j0 = 0 := by
      have h := h1
      rw [hB0j, hB1j] at h
      ring_nf at h ⊢
      exact h
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exact absurd h hz_ne
  -- at a = 1, the first row of B vanishes
  rw [ha_eq] at hSB
  have hrow0 : ∀ j : Fin 3, B 0 j = 0 := by
    intro j
    have h0 := (entries_mul_zero hSB j).1
    have h1 := (entries_mul_zero hSB j).2.1
    have hB1 : B 1 j = 2 * B 0 j + B 2 j := by linarith
    rw [hB1] at h0
    linarith
  exact ⟨ha_eq, Matrix.det_eq_zero_of_row_eq_zero 0 hrow0⟩

end

end awesome_exams.ma103.final.y2023_fall.p2_5
