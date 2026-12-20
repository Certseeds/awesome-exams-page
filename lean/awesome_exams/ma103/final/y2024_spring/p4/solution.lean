module

public import awesome_exams.ma103.final.y2024_spring.p4.statement

import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p4

open scoped Matrix

public section

private def tri (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if (i : ℕ) = (j : ℕ) then 5
    else if (j : ℕ) = (i : ℕ) + 1 then 3
    else if (i : ℕ) = (j : ℕ) + 1 then 2
    else 0

private lemma matA_eq_tri7 : matA = tri 7 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA, tri]

private lemma tri_shift_one (n : ℕ) (i j : Fin n) :
    tri (n + 1) (Fin.succ i) (Fin.succ j) = tri n i j := by
  have c1 : ((i : ℕ) + 1 = (j : ℕ) + 1) ↔ ((i : ℕ) = (j : ℕ)) := by omega
  have c2 : ((j : ℕ) + 1 = (i : ℕ) + 1 + 1) ↔ ((j : ℕ) = (i : ℕ) + 1) := by omega
  have c3 : ((i : ℕ) + 1 = (j : ℕ) + 1 + 1) ↔ ((i : ℕ) = (j : ℕ) + 1) := by omega
  simp only [tri, Fin.val_succ, c1, c2, c3]

private lemma tri_shift_two (n : ℕ) (i j : Fin n) :
    tri (n + 2) (Fin.succ (Fin.succ i)) (Fin.succ (Fin.succ j)) = tri n i j := by
  rw [tri_shift_one (n + 1) (Fin.succ i) (Fin.succ j), tri_shift_one n i j]

private lemma tri_submatrix_succ (n : ℕ) :
    (tri (n + 1)).submatrix Fin.succ Fin.succ = tri n := by
  ext i j
  simp only [Matrix.submatrix_apply]
  exact tri_shift_one n i j

private lemma tri_zero_of_two_le {n : ℕ} {j : Fin (n + 2)} (hj : 2 ≤ (j : ℕ)) :
    tri (n + 2) 0 j = 0 := by
  have h1 : ((0 : Fin (n + 2)) : ℕ) ≠ (j : ℕ) := by
    simpa using (show (0 : ℕ) ≠ (j : ℕ) by omega)
  have h2 : (j : ℕ) ≠ ((0 : Fin (n + 2)) : ℕ) + 1 := by
    simpa using (show (j : ℕ) ≠ (0 : ℕ) + 1 by omega)
  have h3 : ((0 : Fin (n + 2)) : ℕ) ≠ (j : ℕ) + 1 := by simp
  simp only [tri, h1, h2, h3, ↓reduceIte]

private lemma tri_col_zero_of_row_ge_two {n : ℕ} {i : Fin (n + 2)}
    (hi : 2 ≤ (i : ℕ)) : tri (n + 2) i 0 = 0 := by
  have h1 : (i : ℕ) ≠ ((0 : Fin (n + 2)) : ℕ) := by
    simpa using (show (i : ℕ) ≠ (0 : ℕ) by omega)
  have h2 : ((0 : Fin (n + 2)) : ℕ) ≠ (i : ℕ) + 1 := by simp
  have h3 : (i : ℕ) ≠ ((0 : Fin (n + 2)) : ℕ) + 1 := by
    simpa using (show (i : ℕ) ≠ (0 : ℕ) + 1 by omega)
  simp only [tri, h1, h2, h3, ↓reduceIte]

private lemma tri_minor_col0_det (n : ℕ) :
    ((tri (n + 2)).submatrix Fin.succ (1 : Fin (n + 2)).succAbove).det =
      2 * (tri n).det := by
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    (tri (n + 2)).submatrix Fin.succ (1 : Fin (n + 2)).succAbove
  change N.det = 2 * (tri n).det
  have hcol : ∀ i : Fin (n + 1), N i 0 = if i = 0 then 2 else 0 := by
    intro i
    induction i using Fin.cases with
    | zero =>
        change tri (n + 2) (Fin.succ 0)
          ((1 : Fin (n + 2)).succAbove (0 : Fin (n + 1))) = 2
        rw [show (1 : Fin (n + 2)).succAbove (0 : Fin (n + 1)) = 0 from rfl]
        simp [tri]
    | succ j =>
        change tri (n + 2) (Fin.succ (Fin.succ j))
          ((1 : Fin (n + 2)).succAbove (0 : Fin (n + 1))) =
            (if Fin.succ j = 0 then 2 else 0)
        rw [show (1 : Fin (n + 2)).succAbove (0 : Fin (n + 1)) = 0 from rfl]
        simp only [Fin.succ_ne_zero, ↓reduceIte]
        have hi : 2 ≤ ((Fin.succ (Fin.succ j) : Fin (n + 2)) : ℕ) := by
          simp [Fin.val_succ]
        rw [tri_col_zero_of_row_ge_two hi]
  have hsub : N.submatrix (0 : Fin (n + 1)).succAbove Fin.succ = tri n := by
    ext j k
    simp only [N, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.one_succAbove_succ]
    exact tri_shift_two n j k
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, hcol 0, ite_true]
    rw [hsub]
  · intro b _ hb
    simp [hcol b, hb]
  · intro hnot
    exact absurd (Finset.mem_univ (0 : Fin (n + 1))) hnot

private lemma tri_det_rec (n : ℕ) :
    (tri (n + 2)).det = 5 * (tri (n + 1)).det - 6 * (tri n).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hzero : (∑ k : Fin n,
      (-1 : ℝ) ^ ((Fin.succ (Fin.succ k) : Fin (n + 2)) : ℕ) *
        tri (n + 2) 0 (Fin.succ (Fin.succ k)) *
        ((tri (n + 2)).submatrix Fin.succ (Fin.succ (Fin.succ k)).succAbove).det) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hk : 2 ≤ ((Fin.succ (Fin.succ k) : Fin (n + 2)) : ℕ) := by
      simp [Fin.val_succ]
    rw [tri_zero_of_two_le hk]
    ring
  rw [hzero, add_zero]
  have h0 : (tri (n + 2)).submatrix Fin.succ
      (0 : Fin (n + 2)).succAbove = tri (n + 1) := by
    simpa [Fin.succAbove_zero] using tri_submatrix_succ (n + 1)
  have hsucc0 : (Fin.succ (0 : Fin (n + 1)) : Fin (n + 2)) = 1 := by
    apply Fin.ext
    simp
  rw [hsucc0, h0, tri_minor_col0_det n]
  have h00 : tri (n + 2) (0 : Fin (n + 2)) (0 : Fin (n + 2)) = 5 := by
    simp [tri]
  have h01 : tri (n + 2) (0 : Fin (n + 2)) (1 : Fin (n + 2)) = 3 := by
    simp [tri]
  rw [h00, h01]
  norm_num
  ring

theorem p4 : p4_stmt := by
  unfold p4_stmt
  rw [matA_eq_tri7]
  rw [tri_det_rec 5, tri_det_rec 4, tri_det_rec 3, tri_det_rec 2, tri_det_rec 1,
    tri_det_rec 0]
  have h0 : (tri 0).det = 1 := by simp
  have h1 : (tri 1).det = 5 := by simp [tri]
  rw [h0, h1]
  norm_num

end

end awesome_exams.ma103.final.y2024_spring.p4
