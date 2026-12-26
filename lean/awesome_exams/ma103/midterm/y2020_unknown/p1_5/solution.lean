module

public import awesome_exams.ma103.midterm.y2020_unknown.p1_5.statement

import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2020_unknown.p1_5

open scoped Matrix InnerProductSpace

public section

private lemma isUnit_of_mul_isUnit {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : IsUnit (A * B)) : IsUnit A ∧ IsUnit B := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, isUnit_iff_ne_zero, mul_ne_zero_iff] at h
  exact ⟨(Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h.1),
    (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr h.2)⟩

set_option linter.dupNamespace false in
theorem p1_5 : p1_5_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n A
    exact Matrix.rank_eq_finrank_span_cols A
  · intro m n v hz ho
    exact linearIndependent_of_ne_zero_of_inner_eq_zero hz (fun i j hij => ho i j hij)
  · intro h
    have hzero : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      apply h 2
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have h01 := congrFun (congrFun hzero 0) 1
    norm_num at h01
  · intro n A B h
    exact isUnit_of_mul_isUnit A B h

end

end awesome_exams.ma103.midterm.y2020_unknown.p1_5
