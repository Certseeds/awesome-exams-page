module

public import awesome_exams.ma103.midterm.y2022_fall.p4.statement
import Mathlib.Tactic.Linarith.Frontend

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2022_fall.p4

open scoped Matrix

public section

theorem p4_1 : p4_1_stmt := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp [vecα1, vecα2, vecα3, Fin.sum_univ_three] at h0 h1 h2
    have g0 : g 0 = 0 := by linarith
    have g1 : g 1 = 0 := by linarith
    have g2 : g 2 = 0 := by linarith
    intro i
    fin_cases i
    · exact g0
    · exact g1
    · exact g2
  · apply Submodule.eq_top_iff'.mpr
    intro x
    have hx : x = (5 * x 0 + 2 * x 1 - 4 * x 2) • vecα1 +
        (-2 * x 0 - x 1 + 2 * x 2) • vecα2 + (x 0 + x 1 - x 2) • vecα3 := by
      ext i
      fin_cases i <;> simp [vecα1, vecα2, vecα3] <;> ring
    rw [hx]
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 2))

theorem p4_2 : p4_2_stmt := by
  intro T h1 h2 h3
  apply LinearMap.ext
  intro x
  have hx : x = (5 * x 0 + 2 * x 1 - 4 * x 2) • vecα1 +
      (-2 * x 0 - x 1 + 2 * x 2) • vecα2 + (x 0 + x 1 - x 2) • vecα3 := by
    ext i
    fin_cases i <;> simp [vecα1, vecα2, vecα3] <;> ring
  rw [hx, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, repMat,
      vecα1, vecα2, vecα3, valα1, valα2, valα3] <;> ring

theorem p4_3 : p4_3_stmt := by
  change Matrix.det repMat ≠ 0
  have h : Matrix.det repMat = 1 := by
    norm_num [repMat, Matrix.det_fin_three]
  rw [h]
  norm_num

theorem p4 : p4_1_stmt ∧ p4_2_stmt ∧ p4_3_stmt := ⟨p4_1, p4_2, p4_3⟩

end

end awesome_exams.ma103.midterm.y2022_fall.p4
