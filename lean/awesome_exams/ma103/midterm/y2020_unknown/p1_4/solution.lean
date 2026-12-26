module

public import awesome_exams.ma103.midterm.y2020_unknown.p1_4.statement


set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2020_unknown.p1_4

open scoped Matrix

public section

set_option linter.dupNamespace false in
theorem p1_4 : p1_4_stmt := by
  intro t
  have hlow : 2 ≤ Matrix.rank (A t) := by
    have hdet : ((A t).submatrix ![0, 1] ![0, 2]).det ≠ 0 := by
      have heq : (A t).submatrix ![0, 1] ![0, 2] = !![-1, 3; -3, 8] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A]
      rw [heq, Matrix.det_fin_two_of]
      norm_num
    have h2 : ((A t).submatrix ![0, 1] ![0, 2]).rank = 2 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    exact h2 ▸ Matrix.rank_submatrix_le (A t) ![0, 1] ![0, 2]
  have hupp : Matrix.rank (A t) ≤ 2 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hsub : Submodule.span ℝ (Set.range (A t).col) ≤
        Submodule.span ℝ ({(A t).col 0, (A t).col 2} : Set (Fin 3 → ℝ)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · change (A t).col 1 ∈
          Submodule.span ℝ ({(A t).col 0, (A t).col 2} : Set (Fin 3 → ℝ))
        have heq : (A t).col 1 = (-2 : ℝ) • (A t).col 0 := by
          ext j
          fin_cases j <;> norm_num [A]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine le_trans (Submodule.finrank_mono hsub) ?_
    exact (finrank_span_le_ncard _ (Set.toFinite _)).trans (by
      exact le_trans (Set.ncard_insert_le _ _) (by simp))
  omega

end

end awesome_exams.ma103.midterm.y2020_unknown.p1_4
