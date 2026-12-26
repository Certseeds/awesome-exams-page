module

public import awesome_exams.ma103.midterm.y2024_fall.p4.statement
import Mathlib.Tactic.Linarith.Frontend

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p4

@[expose] public section

theorem p4_a : p4_a_stmt := by
  refine ⟨?_, ?_, rfl⟩
  · norm_num [matP, Matrix.det_succ_row_zero, Matrix.det_fin_three,
      Fin.sum_univ_succ, Fin.succAbove, Matrix.cons_val, Fin.succ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [matP, matA, matR, Matrix.mul_apply, Fin.sum_univ_four]

theorem p4_b1 : p4_b1_stmt := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h3 := congrFun hg 3
    simp [Fin.sum_univ_three] at h0 h1 h3
    intro i
    fin_cases i <;> simp <;> linarith
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨j, rfl⟩
      change _ ∈ Set.range (Matrix.mulVecLin matA.transpose)
      fin_cases j
      · exact ⟨![1, 0, 0, 0], by
          ext i
          fin_cases i <;>
            norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA]⟩
      · exact ⟨![-1, 1, 0, 0], by
          ext i
          fin_cases i <;>
            norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA]⟩
      · exact ⟨![-1, 0, 1, 0], by
          ext i
          fin_cases i <;>
            norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA]⟩
    · rintro y ⟨x, rfl⟩
      have hrow : Matrix.mulVecLin matA.transpose x =
          (x 0 + x 1 + x 2 + 3 * x 3) • (![1, 0, 2, 0] : Fin 4 → ℝ) +
          (x 1 + 2 * x 3) • (![0, 1, 1, 0] : Fin 4 → ℝ) +
          (x 2) • (![0, 0, 0, 1] : Fin 4 → ℝ) := by
        ext i
        fin_cases i <;>
          simp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA]
        ring
      rw [hrow]
      apply Submodule.add_mem
      · apply Submodule.add_mem
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (0 : Fin 3)))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (1 : Fin 3)))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (2 : Fin 3)))

theorem p4_b2 : p4_b2_stmt := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp [Fin.sum_univ_three] at h0 h1 h2
    intro i
    fin_cases i <;> simp <;> linarith
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨j, rfl⟩
      change _ ∈ Set.range (Matrix.mulVecLin matA)
      fin_cases j
      · exact ⟨![1, 0, 0, 0], by
          ext i
          fin_cases i <;>
            norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA]⟩
      · exact ⟨![0, 1, 0, 0], by
          ext i
          fin_cases i <;>
            norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA]⟩
      · exact ⟨![0, 0, 0, 1], by
          ext i
          fin_cases i <;>
            norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA]⟩
    · rintro y ⟨x, rfl⟩
      have hcol : Matrix.mulVecLin matA x =
          (x 0 + 2 * x 2) • (![1, 1, 1, 3] : Fin 4 → ℝ) +
          (x 1 + x 2) • (![0, 1, 0, 2] : Fin 4 → ℝ) +
          (x 3) • (![0, 0, 1, 0] : Fin 4 → ℝ) := by
        ext i
        fin_cases i <;>
          simp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA]
        all_goals ring
      rw [hcol]
      apply Submodule.add_mem
      · apply Submodule.add_mem
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (0 : Fin 3)))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (1 : Fin 3)))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (2 : Fin 3)))

theorem p4_b3 : p4_b3_stmt := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h3 := congrFun hg 3
    simpa using h3
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨j, rfl⟩
      fin_cases j
      change Matrix.mulVecLin matA.transpose _ = 0
      ext i
      fin_cases i <;>
        norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA]
    · intro x hx
      change Matrix.mulVecLin matA.transpose x = 0 at hx
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      have h2 := congrFun hx 2
      have h3 := congrFun hx 3
      simp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA] at h0 h1 h2 h3
      have hx_eq : x = (x 3) • (![-1, -2, 0, 1] : Fin 4 → ℝ) := by
        ext i
        fin_cases i <;> simp <;> linarith
      rw [hx_eq]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self (0 : Fin 1)))

theorem p4_c : p4_c_stmt := by
  intro x
  constructor
  · intro hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    have h2 := congrFun hx 2
    have h3 := congrFun hx 3
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA, vecB] at h0 h1 h2 h3
    refine ⟨x 2 - 1, ?_⟩
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨k, rfl⟩
    ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA, vecB] <;> ring

end

end awesome_exams.ma103.midterm.y2024_fall.p4
