module

public import awesome_exams.ma103.final.y2024_spring.p3.statement

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p3

open scoped Matrix

public section

theorem p3_a : p3_a_stmt := by
  unfold p3_a_stmt
  unfold Matrix.charpoly
  rw [Matrix.det_fin_three]
  simp [Matrix.charmatrix, matA, Polynomial.C_ofNat]
  ring

private lemma sqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sqrt6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)

private noncomputable def Q3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt 3 / 3, Real.sqrt 2 / 2, Real.sqrt 6 / 6;
     Real.sqrt 3 / 3, -(Real.sqrt 2 / 2), Real.sqrt 6 / 6;
     Real.sqrt 3 / 3, 0, -(Real.sqrt 6 / 3)]

private lemma Q3_orthogonal : Q3ᵀ * Q3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q3, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> norm_num [sqrt2_sq, sqrt3_sq, sqrt6_sq]

private lemma Q3_matA_mul_Q : matA * Q3 = Q3 * Matrix.diagonal ![8, 2, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q3, matA, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal] <;>
    ring_nf

theorem p3_b : p3_b_stmt := by
  refine ⟨Q3, Q3_orthogonal, ?_⟩
  calc
    Q3ᵀ * matA * Q3 = Q3ᵀ * (matA * Q3) := by rw [Matrix.mul_assoc]
    _ = Q3ᵀ * (Q3 * Matrix.diagonal ![8, 2, 2]) := by rw [Q3_matA_mul_Q]
    _ = (Q3ᵀ * Q3) * Matrix.diagonal ![8, 2, 2] := by rw [← Matrix.mul_assoc]
    _ = 1 * Matrix.diagonal ![8, 2, 2] := by rw [Q3_orthogonal]
    _ = Matrix.diagonal ![8, 2, 2] := by rw [Matrix.one_mul]

private lemma matA_eq :
    matA = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 : ℝ) • matJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA, matJ] <;> norm_num

private lemma matJ_mul_matJ : matJ * matJ = (3 : ℝ) • matJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matJ, Matrix.mul_apply]

private lemma p3_c_aux (k : ℕ) :
    matA ^ k = (2 : ℝ) ^ k • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (((8 : ℝ) ^ k - (2 : ℝ) ^ k) / 3) • matJ := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [pow_succ, ih, matA_eq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, matJ_mul_matJ, smul_smul, smul_add]
      rw [← add_smul, add_assoc, ← add_smul]
      have h1 : 2 * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]
        ring
      have h2 : 2 * (((8 : ℝ) ^ k - (2 : ℝ) ^ k) / 3) +
          ((2 : ℝ) ^ (k + 1) + 2 * (((8 : ℝ) ^ k - (2 : ℝ) ^ k) / 3 * 3)) =
          ((8 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (k + 1)) / 3 := by
        rw [pow_succ, pow_succ]
        field_simp
        ring
      rw [h1, h2]

theorem p3_c : p3_c_stmt := by
  intro k hk
  exact p3_c_aux k

theorem p3 : p3_stmt := ⟨p3_a, p3_b, p3_c⟩

end

end awesome_exams.ma103.final.y2024_spring.p3
