module

public import awesome_exams.ma103.final.y2023_fall.p3.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2023_fall.p3

open scoped Matrix

public section

private noncomputable def matT : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-3, -4, -6, 1, 9;
     3, 4, 7, 0, -9;
     -2, -3, -5, 0, 6;
     -3, -4, -7, 1, 9;
     2, 3, 5, 0, -5]

private lemma matT_mul_matS : matT * matS = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matT, matS, Matrix.mul_apply, Fin.sum_univ_five] <;>
    norm_num

private lemma matA_mul_matS : matA * matS = matS * diagLambda := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matA, matS, diagLambda, Matrix.mul_apply, Matrix.diagonal,
      Fin.sum_univ_five] <;>
    norm_num

theorem p3_a : p3_a_stmt := by
  unfold p3_a_stmt
  have hdet : IsUnit matS.det :=
    Matrix.isUnit_det_of_left_inverse matT_mul_matS
  refine ⟨hdet, ?_⟩
  have h1 : matS⁻¹ * (matS * diagLambda) = diagLambda := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul matS hdet, Matrix.one_mul]
  calc
    matS⁻¹ * matA * matS = matS⁻¹ * (matA * matS) := by rw [Matrix.mul_assoc]
    _ = matS⁻¹ * (matS * diagLambda) := by rw [matA_mul_matS]
    _ = diagLambda := h1

private lemma matA_sq : matA ^ 2 = matA := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matA, Matrix.mul_apply, Fin.sum_univ_five] <;>
    norm_num

theorem p3_b : p3_b_stmt := by
  unfold p3_b_stmt
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hkpos : 0 < k + 1 := Nat.succ_pos k
      calc
        matA ^ (k + 1 + 1) = matA ^ (k + 1) * matA := by rw [pow_succ]
        _ = matA * matA := by rw [ih hkpos]
        _ = matA ^ 2 := by rw [pow_two]
        _ = matA := matA_sq

theorem p3 : p3_stmt := ⟨p3_a, p3_b⟩

end

end awesome_exams.ma103.final.y2023_fall.p3
