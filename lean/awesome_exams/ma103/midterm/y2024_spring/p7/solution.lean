module

public import awesome_exams.ma103.midterm.y2024_spring.p7.statement
import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_spring.p7

open scoped Matrix

@[expose] public section

/-- 第 (A) 问：计算 `(A * B) ^ 2` 的字面值。 -/
theorem p7_1 : p7_1_stmt := by
  intro A B hAB
  rw [hAB]
  norm_num [matM, pow_two, Matrix.mul_apply, Fin.sum_univ_three]

/-- 第 (B) 问：由秩论证取出左逆 `L` 与右逆 `R`，计算得 `B * A = 9 • 1`。 -/
theorem p7_2 : p7_2_stmt := by
  intro A B hAB
  have hM2 : matM ^ 2 = 9 • matM := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [matM, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  have hA_le : A.rank ≤ 2 := A.rank_le_width
  have hM_le : matM.rank ≤ 2 := by
    rw [← hAB]
    exact (Matrix.rank_mul_le_left A B).trans hA_le
  have hsub : matM.submatrix ![0, 1] ![0, 1] = !![8, 0; -(3 / 2), 9] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matM, Matrix.submatrix]
  have hsub_rank : (matM.submatrix ![0, 1] ![0, 1]).rank = 2 := by
    rw [hsub]
    have hdet : (!![8, 0; -(3 / 2), 9] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
      norm_num [Matrix.det_fin_two]
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hM_ge : 2 ≤ matM.rank := by
    rw [← hsub_rank]
    exact Matrix.rank_submatrix_le matM ![0, 1] ![0, 1]
  have hM_rank : matM.rank = 2 := le_antisymm hM_le hM_ge
  have hA_rank : A.rank = 2 := by
    have hAB_le : (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
    rw [hAB] at hAB_le
    omega
  have hB_le : B.rank ≤ 2 := B.rank_le_height
  have hB_rank : B.rank = 2 := by
    have hAB_le : (A * B).rank ≤ B.rank := Matrix.rank_mul_le_right A B
    rw [hAB, hM_rank] at hAB_le
    omega
  obtain ⟨L, hLA⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr (by rw [hA_rank]; simp))
  obtain ⟨R, hBR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by rw [hB_rank]; simp))
  calc
    B * A = (L * A) * (B * A) * (B * R) := by rw [hLA, hBR, one_mul, mul_one]
    _ = L * (A * B) ^ 2 * R := by simp only [pow_two, Matrix.mul_assoc]
    _ = L * matM ^ 2 * R := by rw [hAB]
    _ = L * (9 • matM) * R := by rw [hM2]
    _ = 9 • (L * matM * R) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = 9 • ((L * A) * (B * R)) := by rw [← hAB]; simp only [Matrix.mul_assoc]
    _ = 9 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hLA, hBR, one_mul]

/-- 第七大题总命题。 -/
theorem p7 : p7_stmt := ⟨p7_1, p7_2⟩

end

end awesome_exams.ma103.midterm.y2024_spring.p7
