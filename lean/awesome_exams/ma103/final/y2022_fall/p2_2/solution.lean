module

public import awesome_exams.ma103.final.y2022_fall.p2_2.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p2_2

open scoped Matrix

public section

private lemma matA_transpose_mul :
    matAᵀ * matA = !![17, 8; 8, 17] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matA, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma sqrt2_ne_zero : Real.sqrt 2 ≠ 0 := by
  exact ne_of_gt (Real.sqrt_pos_of_pos (by norm_num))

private lemma sv_53 : AreSingularValues matA ![5, 3] := by
  constructor
  · intro i
    fin_cases i <;> norm_num
  · let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1 / Real.sqrt 2, 1 / Real.sqrt 2;
         1 / Real.sqrt 2, -1 / Real.sqrt 2]
    have hQ : IsOrthogonal2 Q := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [sqrt2_ne_zero] <;>
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    refine ⟨Q, hQ, ?_⟩
    rw [matA_transpose_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;>
      field_simp [sqrt2_ne_zero] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma sv_35 : AreSingularValues matA ![3, 5] := by
  constructor
  · intro i
    fin_cases i <;> norm_num
  · let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1 / Real.sqrt 2, 1 / Real.sqrt 2;
         -1 / Real.sqrt 2, 1 / Real.sqrt 2]
    have hQ : IsOrthogonal2 Q := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [sqrt2_ne_zero] <;>
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    refine ⟨Q, hQ, ?_⟩
    rw [matA_transpose_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;>
      field_simp [sqrt2_ne_zero] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem p2_2 : p2_2_stmt := by
  constructor
  · exact sv_53
  · intro s
    constructor
    · intro hs
      obtain ⟨hsnonneg, R, hRorth, hEq⟩ := hs
      have hRdet : R.det * R.det = 1 := by
        have h := congrArg Matrix.det hRorth
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
        linarith
      have hsum : s 0 ^ 2 + s 1 ^ 2 = 34 := by
        have hMtrace : (matAᵀ * matA).trace = 34 := by
          rw [matA_transpose_mul]
          simp [Matrix.trace, Fin.sum_univ_two]
          norm_num
        have h := congrArg Matrix.trace hEq
        rw [hMtrace] at h
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRorth, Matrix.one_mul,
          Matrix.trace_diagonal] at h
        rw [Fin.sum_univ_two] at h
        linarith
      have hprod : s 0 ^ 2 * s 1 ^ 2 = 225 := by
        have hMdet : (matAᵀ * matA).det = 225 := by
          rw [matA_transpose_mul]
          norm_num [Matrix.det_fin_two]
        have h := congrArg Matrix.det hEq
        rw [hMdet] at h
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
          Matrix.det_diagonal] at h
        rw [Fin.prod_univ_two] at h
        nlinarith [h, hRdet]
      have hfac : (s 0 ^ 2 - 25) * (s 0 ^ 2 - 9) = 0 := by
        nlinarith [hsum, hprod]
      rcases mul_eq_zero.mp hfac with h0 | h0
      · have hs0 : s 0 = 5 := by
          have hfac' : (s 0 - 5) * (s 0 + 5) = 0 := by nlinarith [h0]
          have hpos : s 0 + 5 ≠ 0 := by linarith [hsnonneg 0]
          have : s 0 - 5 = 0 := (mul_eq_zero.mp hfac').resolve_right hpos
          linarith
        have h1sq : s 1 ^ 2 = 9 := by nlinarith [hsum, hs0]
        have hs1 : s 1 = 3 := by
          have hfac' : (s 1 - 3) * (s 1 + 3) = 0 := by nlinarith [h1sq]
          have hpos : s 1 + 3 ≠ 0 := by linarith [hsnonneg 1]
          have : s 1 - 3 = 0 := (mul_eq_zero.mp hfac').resolve_right hpos
          linarith
        exact Or.inl ⟨hs0, hs1⟩
      · have hs0 : s 0 = 3 := by
          have hfac' : (s 0 - 3) * (s 0 + 3) = 0 := by nlinarith [h0]
          have hpos : s 0 + 3 ≠ 0 := by linarith [hsnonneg 0]
          have : s 0 - 3 = 0 := (mul_eq_zero.mp hfac').resolve_right hpos
          linarith
        have h1sq : s 1 ^ 2 = 25 := by nlinarith [hsum, hs0]
        have hs1 : s 1 = 5 := by
          have hfac' : (s 1 - 5) * (s 1 + 5) = 0 := by nlinarith [h1sq]
          have hpos : s 1 + 5 ≠ 0 := by linarith [hsnonneg 1]
          have : s 1 - 5 = 0 := (mul_eq_zero.mp hfac').resolve_right hpos
          linarith
        exact Or.inr ⟨hs0, hs1⟩
    · rintro (⟨hs0, hs1⟩ | ⟨hs0, hs1⟩)
      · have hs : s = ![5, 3] := by
          funext i
          fin_cases i <;> simp [hs0, hs1]
        rw [hs]
        exact sv_53
      · have hs : s = ![3, 5] := by
          funext i
          fin_cases i <;> simp [hs0, hs1]
        rw [hs]
        exact sv_35

end

end awesome_exams.ma103.final.y2022_fall.p2_2
