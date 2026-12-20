module

public import awesome_exams.ma103.final.y2022_fall.p2_1.statement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p2_1

open scoped Matrix

public section

theorem p2_1 : p2_1_stmt := by
  intro A v1 v2 hlin he1 he2 hrel
  obtain ⟨l1, hv1ne, hA1⟩ := he1
  obtain ⟨l2, hv2ne, hA2⟩ := he2
  have hA1sq : (A ^ 2) *ᵥ v1 = (l1 ^ 2) • v1 := by
    calc (A ^ 2) *ᵥ v1 = A *ᵥ (A *ᵥ v1) := by
          rw [pow_two, ← Matrix.mulVec_mulVec]
      _ = A *ᵥ (l1 • v1) := by rw [hA1]
      _ = l1 • (A *ᵥ v1) := by rw [Matrix.mulVec_smul]
      _ = l1 • (l1 • v1) := by rw [hA1]
      _ = (l1 * l1) • v1 := by rw [smul_smul]
      _ = (l1 ^ 2) • v1 := by rw [sq]
  have hA2sq : (A ^ 2) *ᵥ v2 = (l2 ^ 2) • v2 := by
    calc (A ^ 2) *ᵥ v2 = A *ᵥ (A *ᵥ v2) := by
          rw [pow_two, ← Matrix.mulVec_mulVec]
      _ = A *ᵥ (l2 • v2) := by rw [hA2]
      _ = l2 • (A *ᵥ v2) := by rw [Matrix.mulVec_smul]
      _ = l2 • (l2 • v2) := by rw [hA2]
      _ = (l2 * l2) • v2 := by rw [smul_smul]
      _ = (l2 ^ 2) • v2 := by rw [sq]
  have hpair : (l1 ^ 2) • v1 + (-(l2 ^ 2)) • v2 =
      (2 : ℂ) • v1 + (1 : ℂ) • v2 := by
    have hsub : (A ^ 2) *ᵥ (v1 - v2) = (l1 ^ 2) • v1 - (l2 ^ 2) • v2 := by
      rw [Matrix.mulVec_sub, hA1sq, hA2sq]
    rw [hsub] at hrel
    simpa [sub_eq_add_neg, one_smul] using hrel
  have hcoef := LinearIndependent.eq_of_pair hlin hpair
  have h1sq : l1 ^ 2 = 2 := hcoef.1
  have h2neg : -(l2 ^ 2) = 1 := hcoef.2
  have h2sq : l2 ^ 2 = -1 := by
    calc l2 ^ 2 = -(-(l2 ^ 2)) := by ring
      _ = -1 := by rw [h2neg]
  -- Build the matrix whose columns are v1 and v2.
  let P : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if j = 0 then v1 i else v2 i
  have hPcol : P.col = ![v1, v2] := by
    funext j i
    rw [Matrix.col_apply]
    fin_cases j <;> simp [P]
  have hPunit : IsUnit P := by
    rw [← Matrix.linearIndependent_col_iff_isUnit]
    simpa [hPcol] using hlin
  have hPdetunit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hPunit
  have hPdet : P.det ≠ 0 := isUnit_iff_ne_zero.mp hPdetunit
  have hAP : A * P = P * Matrix.diagonal ![l1, l2] := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    fin_cases j
    · have h : A i 0 * v1 0 + A i 1 * v1 1 = l1 * v1 i := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hA1 i
      calc
        ∑ k : Fin 2, A i k * P k 0 = A i 0 * v1 0 + A i 1 * v1 1 := by
          simp [P, Fin.sum_univ_two]
        _ = l1 * v1 i := h
        _ = ∑ k : Fin 2, P i k * Matrix.diagonal ![l1, l2] k 0 := by
          simp [P, Matrix.diagonal_apply, Fin.sum_univ_two, mul_comm]
    · have h : A i 0 * v2 0 + A i 1 * v2 1 = l2 * v2 i := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hA2 i
      calc
        ∑ k : Fin 2, A i k * P k 1 = A i 0 * v2 0 + A i 1 * v2 1 := by
          simp [P, Fin.sum_univ_two]
        _ = l2 * v2 i := h
        _ = ∑ k : Fin 2, P i k * Matrix.diagonal ![l1, l2] k 1 := by
          simp [P, Matrix.diagonal_apply, Fin.sum_univ_two, mul_comm]
  have hAdet : A.det = l1 * l2 := by
    have h := congrArg Matrix.det hAP
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have h' : A.det * P.det = (l1 * l2) * P.det := by
      rw [h]
      ring
    exact mul_right_cancel₀ hPdet h'
  have hl1pow : l1 ^ 4 = 4 := by
    calc l1 ^ 4 = (l1 ^ 2) ^ 2 := by ring
      _ = (4 : ℂ) := by rw [h1sq]; norm_num
  have hl2pow : l2 ^ 4 = 1 := by
    calc l2 ^ 4 = (l2 ^ 2) ^ 2 := by ring
      _ = (1 : ℂ) := by rw [h2sq]; norm_num
  rw [Matrix.det_pow, hAdet]
  calc (l1 * l2) ^ 4 = l1 ^ 4 * l2 ^ 4 := by ring
    _ = 4 := by rw [hl1pow, hl2pow]; norm_num

end

end awesome_exams.ma103.final.y2022_fall.p2_1
