module

public import awesome_exams.ma103.midterm.y2023_fall.p3.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2023_fall.p3

@[expose] public section

theorem p3_1 : p3_1_stmt := by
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
      · exact ⟨![1, 0, 0, 0, 0], by
          ext i
          fin_cases i <;>
            norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_five, matA]⟩
      · exact ⟨![0, 1, 0, 0, 0], by
          ext i
          fin_cases i <;>
            norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_five, matA]⟩
      · exact ⟨![0, 0, 0, 1, 0], by
          ext i
          fin_cases i <;>
            norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_five, matA]⟩
    · rintro y ⟨x, rfl⟩
      have hcol : Matrix.mulVecLin matA x =
          (x 0 + x 2 + 3 * x 4) • (![1, 0, -1, 2] : Fin 4 → ℝ) +
          (x 1 + 2 * x 2 + x 4) • (![2, 1, 1, 0] : Fin 4 → ℝ) +
          (x 3 + x 4) • (![1, 1, 3, 1] : Fin 4 → ℝ) := by
        ext i
        fin_cases i <;>
          simp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_five, matA] <;> ring
      rw [hcol]
      apply Submodule.add_mem
      · apply Submodule.add_mem
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (0 : Fin 3)))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (1 : Fin 3)))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (2 : Fin 3)))

theorem p3_2 : p3_2_stmt := by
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
      · exact ⟨![2, -5, 1, 0], by
          ext i
          fin_cases i <;>
            norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA]⟩
      · exact ⟨![-1, 4, -1, 0], by
          ext i
          fin_cases i <;>
            norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA]⟩
      · exact ⟨![1, -3, 1, 0], by
          ext i
          fin_cases i <;>
            norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA]⟩
    · rintro y ⟨x, rfl⟩
      have hrow : Matrix.mulVecLin matA.transpose x =
          (x 0 - x 2 + 2 * x 3) • (![1, 0, 1, 0, 3] : Fin 5 → ℝ) +
          (2 * x 0 + x 1 + x 2) • (![0, 1, 2, 0, 1] : Fin 5 → ℝ) +
          (x 0 + x 1 + 3 * x 2 + x 3) • (![0, 0, 0, 1, 1] : Fin 5 → ℝ) := by
        ext i
        fin_cases i <;>
          simp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA] <;> ring
      rw [hrow]
      apply Submodule.add_mem
      · apply Submodule.add_mem
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (0 : Fin 3)))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (1 : Fin 3)))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (2 : Fin 3)))

theorem p3_3 : p3_3_stmt := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h2 := congrFun hg 2
    have h4 := congrFun hg 4
    simp [Fin.sum_univ_two] at h2 h4
    intro i
    fin_cases i <;> simp <;> linarith
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨j, rfl⟩
      fin_cases j <;>
        (change Matrix.mulVecLin matA _ = 0
         ext i
         fin_cases i <;>
           norm_num [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_five, matA])
    · intro x hx
      change Matrix.mulVecLin matA x = 0 at hx
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      have h2 := congrFun hx 2
      have h3 := congrFun hx 3
      simp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_five, matA] at h0 h1 h2 h3
      have hx_eq : x = (x 2) • (![-1, -2, 1, 0, 0] : Fin 5 → ℝ) +
          (x 4) • (![-3, -1, 0, -1, 1] : Fin 5 → ℝ) := by
        ext i
        fin_cases i <;> simp <;> linarith
      rw [hx_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))))

theorem p3_4 : p3_4_stmt := by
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
      have h4 := congrFun hx 4
      simp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA] at h0 h1 h2 h3 h4
      have hx_eq : x = (x 3) • (![-5, 13, -3, 1] : Fin 4 → ℝ) := by
        ext i
        fin_cases i <;> simp <;> linarith
      rw [hx_eq]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self (0 : Fin 1)))

theorem p3_5 : p3_5_stmt := by
  constructor
  · funext i
    fin_cases i <;> norm_num [matA]
  · funext i
    fin_cases i <;> norm_num [matA]

end

end awesome_exams.ma103.midterm.y2023_fall.p3
