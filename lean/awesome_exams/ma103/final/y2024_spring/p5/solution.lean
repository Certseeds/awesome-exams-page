module

public import awesome_exams.ma103.final.y2024_spring.p5.statement

import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p5

open scoped Matrix

public section

private noncomputable def Ginv : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 6 : ℝ) • !![35, -27; -27, 21]

private noncomputable def P0 : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 6 : ℝ) • !![2, -2, 2; -2, 5, 1; 2, 1, 5]

private lemma Ginv_mul : Ginv * (matAᵀ * matA) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ginv, matA, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    norm_num

private lemma matP_eq_P0 : matP = P0 := by
  unfold matP
  rw [Matrix.inv_eq_left_inv Ginv_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matA, Ginv, P0, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

private lemma matP_mul_vec1 : matP *ᵥ vec1 = (1 : ℝ) • vec1 := by
  rw [matP_eq_P0]
  ext i
  fin_cases i <;>
    simp [P0, vec1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

private lemma matP_mul_vec2 : matP *ᵥ vec2 = (1 : ℝ) • vec2 := by
  rw [matP_eq_P0]
  ext i
  fin_cases i <;>
    simp [P0, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

private lemma matP_mul_vec0 : matP *ᵥ vec0 = (0 : ℝ) • vec0 := by
  rw [matP_eq_P0]
  ext i
  fin_cases i <;>
    simp [P0, vec0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

private lemma basisMat_det : basisMat.det = 6 := by
  simp [basisMat, Matrix.det_fin_three]
  norm_num

private lemma vec_linearIndependent : LinearIndependent ℝ ![vec1, vec2, vec0] := by
  have hdet : basisMat.det ≠ 0 := by
    rw [basisMat_det]
    norm_num
  have hcols : LinearIndependent ℝ basisMat.col :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hfamily : (basisMat.col : Fin 3 → Fin 3 → ℝ) = ![vec1, vec2, vec0] := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [basisMat, vec1, vec2, vec0, Matrix.col]
  rwa [hfamily] at hcols

private lemma matP_mul_basis :
    matP * basisMat = basisMat * Matrix.diagonal ![1, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matP_eq_P0, P0, basisMat, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.diagonal] <;>
    norm_num

theorem p5_a : p5_a_stmt := by
  have hchar_diag : (Matrix.diagonal (![1, 1, 0] : Fin 3 → ℝ)).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 1) ^ 2 := by
    rw [Matrix.charpoly_diagonal]
    simp [Fin.prod_univ_three]
    ring
  have hchar : matP.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 1) ^ 2 := by
    rw [Matrix.charpoly_eq_of_mul_eq_mul (P := basisMat)
      (by rw [basisMat_det]; norm_num) matP_mul_basis]
    exact hchar_diag
  exact ⟨hchar, matP_mul_vec1, matP_mul_vec2, matP_mul_vec0, vec_linearIndependent⟩

theorem p5_b : p5_b_stmt := by
  have hdetUnit : IsUnit basisMat.det := by
    rw [basisMat_det]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hunit : IsUnit basisMat := (Matrix.isUnit_iff_isUnit_det basisMat).mpr hdetUnit
  refine ⟨basisMat, hunit, ![1, 1, 0], ?_⟩
  have hBinv_mul : basisMat⁻¹ * basisMat = 1 :=
    Matrix.nonsing_inv_mul basisMat hdetUnit
  calc
    basisMat⁻¹ * matP * basisMat = basisMat⁻¹ * (matP * basisMat) := by
      rw [Matrix.mul_assoc]
    _ = basisMat⁻¹ * (basisMat * Matrix.diagonal ![1, 1, 0]) := by
      rw [matP_mul_basis]
    _ = (basisMat⁻¹ * basisMat) * Matrix.diagonal ![1, 1, 0] := by
      rw [← Matrix.mul_assoc]
    _ = 1 * Matrix.diagonal ![1, 1, 0] := by rw [hBinv_mul]
    _ = Matrix.diagonal ![1, 1, 0] := by rw [Matrix.one_mul]

theorem p5 : p5_stmt := ⟨p5_a, p5_b⟩

end

end awesome_exams.ma103.final.y2024_spring.p5
