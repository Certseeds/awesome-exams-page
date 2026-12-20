module

public import awesome_exams.ma103.final.y2023_fall.p2_3.statement
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2023_fall.p2_3

open scoped Matrix

public section

private noncomputable def powMat (k : ℕ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 1, (k : ℝ), (k : ℝ) * ((k : ℝ) - 1) / 2;
     0, 0, 0, 1, (k : ℝ);
     0, 0, 0, 0, 1]

private lemma powMat_succ (k : ℕ) : powMat k * matA = powMat (k + 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [powMat, matA, Matrix.mul_apply, Fin.sum_univ_five] <;>
    ring

private lemma matA_sq : matA ^ 2 = powMat 2 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [powMat, matA, Matrix.mul_apply, Fin.sum_univ_five] <;>
    norm_num

theorem p2_3 : p2_3_stmt := by
  unfold p2_3_stmt
  have hpower : matA ^ 2024 = powMat 2024 := by
    have hstep : ∀ m : ℕ, matA ^ (m + 2) = powMat (m + 2) := by
      intro m
      induction m with
      | zero => simpa using matA_sq
      | succ m ih =>
        have h1 : m.succ + 2 = (m + 2) + 1 := by omega
        rw [h1, pow_succ, ih, powMat_succ]
    have h := hstep 2022
    simpa using h
  rw [hpower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [powMat, matA2024]
  norm_num

end

end awesome_exams.ma103.final.y2023_fall.p2_3
