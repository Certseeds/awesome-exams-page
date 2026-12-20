module

public import awesome_exams.ma103.final.y2024_spring.p6.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p6

open scoped Matrix

public section

private lemma quad_eval (lam : ℝ) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (quadMat lam *ᵥ x) =
      (lam + 1) * (((x 0 + x 1) ^ 2) / 2 + ((x 0 - x 1 + 2 * x 2) ^ 2) / 6) +
        (lam - 2) * ((x 0 - x 1 - x 2) ^ 2 / 3) := by
  simp [quadMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private lemma sum_sq_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  have hne0 : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≠ 0 := by
    intro hS
    apply hx
    have h0 : (x 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : (x 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : (x 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp h0
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp h1
    have hx2 : x 2 = 0 := sq_eq_zero_iff.mp h2
    funext i
    fin_cases i <;> simp [hx0, hx1, hx2]
  have hnonneg : 0 ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by positivity
  exact lt_of_le_of_ne hnonneg (Ne.symm hne0)

private lemma sum_sq_eq (x0 x1 x2 : ℝ) :
    ((x0 + x1) ^ 2) / 2 + ((x0 - x1 + 2 * x2) ^ 2) / 6 +
        (x0 - x1 - x2) ^ 2 / 3 =
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by
  ring

theorem p6_a : p6_a_stmt := by
  intro lam
  constructor
  · intro hpos
    by_contra hnot
    have hle : lam ≤ 2 := le_of_not_gt hnot
    let x : Fin 3 → ℝ := ![1, -1, -1]
    have hx : x ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      simp [x] at h00
    have hq := hpos x hx
    have heval : x ⬝ᵥ (quadMat lam *ᵥ x) = 3 * (lam - 2) := by
      simp [x, quadMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [heval] at hq
    nlinarith
  · intro hgt x hx
    let A : ℝ := ((x 0 + x 1) ^ 2) / 2 + ((x 0 - x 1 + 2 * x 2) ^ 2) / 6
    let B : ℝ := (x 0 - x 1 - x 2) ^ 2 / 3
    have hAB : A + B = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      dsimp [A, B]
      exact sum_sq_eq (x 0) (x 1) (x 2)
    have hSpos : 0 < A + B := by
      rw [hAB]
      exact sum_sq_pos hx
    have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
    have hQ : x ⬝ᵥ (quadMat lam *ᵥ x) = (lam + 1) * A + (lam - 2) * B := by
      rw [quad_eval]
    have hrewrite : (lam + 1) * A + (lam - 2) * B =
        (lam - 2) * (A + B) + 3 * A := by ring
    have hprod : 0 < (lam - 2) * (A + B) :=
      mul_pos (by linarith) hSpos
    have h3A : 0 ≤ 3 * A := by nlinarith
    linarith

theorem p6_b : p6_b_stmt := by
  intro lam
  constructor
  · intro hneg
    by_contra hnot
    have hge : -1 ≤ lam := le_of_not_gt hnot
    let x : Fin 3 → ℝ := ![1, 1, 0]
    have hx : x ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      simp [x] at h00
    have hq := hneg x hx
    have heval : x ⬝ᵥ (quadMat lam *ᵥ x) = 2 * (lam + 1) := by
      simp [x, quadMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [heval] at hq
    nlinarith
  · intro hlt x hx
    let A : ℝ := ((x 0 + x 1) ^ 2) / 2 + ((x 0 - x 1 + 2 * x 2) ^ 2) / 6
    let B : ℝ := (x 0 - x 1 - x 2) ^ 2 / 3
    have hAB : A + B = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      dsimp [A, B]
      exact sum_sq_eq (x 0) (x 1) (x 2)
    have hSpos : 0 < A + B := by
      rw [hAB]
      exact sum_sq_pos hx
    have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
    have hQ : x ⬝ᵥ (quadMat lam *ᵥ x) = (lam + 1) * A + (lam - 2) * B := by
      rw [quad_eval]
    have hrewrite : (lam + 1) * A + (lam - 2) * B =
        (lam + 1) * (A + B) - 3 * B := by ring
    have hnegprod : (lam + 1) * (A + B) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hSpos
    have hle : (lam + 1) * (A + B) - 3 * B ≤ (lam + 1) * (A + B) := by
      nlinarith
    linarith

private lemma sqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sqrt6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)

private noncomputable def Q6 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt 2 / 2, Real.sqrt 6 / 6, Real.sqrt 3 / 3;
     Real.sqrt 2 / 2, -(Real.sqrt 6 / 6), -(Real.sqrt 3 / 3);
     0, Real.sqrt 6 / 3, -(Real.sqrt 3 / 3)]

private lemma Q6_orthogonal : Q6ᵀ * Q6 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q6, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> norm_num [sqrt2_sq, sqrt3_sq, sqrt6_sq]

private lemma Q6_quadMat_mul_Q :
    quadMat 3 * Q6 = Q6 * Matrix.diagonal ![4, 4, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q6, quadMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal] <;>
    ring_nf

theorem p6_c : p6_c_stmt := by
  refine ⟨(p6_a 3).mpr (by norm_num), Q6, Q6_orthogonal, ?_⟩
  calc
    Q6ᵀ * quadMat 3 * Q6 = Q6ᵀ * (quadMat 3 * Q6) := by rw [Matrix.mul_assoc]
    _ = Q6ᵀ * (Q6 * Matrix.diagonal ![4, 4, 1]) := by rw [Q6_quadMat_mul_Q]
    _ = (Q6ᵀ * Q6) * Matrix.diagonal ![4, 4, 1] := by rw [← Matrix.mul_assoc]
    _ = 1 * Matrix.diagonal ![4, 4, 1] := by rw [Q6_orthogonal]
    _ = Matrix.diagonal ![4, 4, 1] := by rw [Matrix.one_mul]

theorem p6 : p6_stmt := ⟨p6_a, p6_b, p6_c⟩

end

end awesome_exams.ma103.final.y2024_spring.p6
