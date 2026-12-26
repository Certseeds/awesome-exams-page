module

public import awesome_exams.ma103.final.y2024_spring.p1_4.statement

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p1_4

open scoped Matrix

public section

private lemma isDiagonalizable_of_eigenbasis (M P : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ)
    (hdet : P.det ≠ 0) (hMP : M * P = P * Matrix.diagonal d) : IsDiagonalizable M := by
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨P, (Matrix.isUnit_iff_isUnit_det P).mpr hPunit, d, ?_⟩
  calc P⁻¹ * M * P = P⁻¹ * (M * P) := by simp only [Matrix.mul_assoc]
    _ = P⁻¹ * (P * Matrix.diagonal d) := by rw [hMP]
    _ = (P⁻¹ * P) * Matrix.diagonal d := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal d := by rw [Matrix.nonsing_inv_mul P hPunit, Matrix.one_mul]

theorem p1_4 : p1_4_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨P, hPunit, d, hPDP⟩
    have hPdetUnit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hPunit
    have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdetUnit
    have hAP_eq : matA * P = P * Matrix.diagonal d := by
      calc
        matA * P = (P * P⁻¹) * matA * P := by rw [hPPinv, Matrix.one_mul]
        _ = P * (P⁻¹ * matA * P) := by simp only [Matrix.mul_assoc]
        _ = P * Matrix.diagonal d := by rw [hPDP]
    have hcol_eq : ∀ j : Fin 3, matA *ᵥ P.col j = d j • P.col j := by
      intro j
      ext i
      have hij := congrFun (congrFun hAP_eq i) j
      have hleft : (matA *ᵥ P.col j) i = (matA * P) i j := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col,
          Fin.sum_univ_three]
      have hright : (d j • P.col j) i = (P * Matrix.diagonal d) i j := by
        simp [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal, Matrix.col]
        ring
      rw [hleft, hright, hij]
    have hrow0 : ∀ j : Fin 3, P 0 j = 0 := by
      intro j
      have hv0 : (P.col j) 0 = 0 := by
        by_cases hd : d j = 0
        · have h1 : (P.col j) 0 = d j * (P.col j) 1 := by
            have h := congrFun (hcol_eq j) (1 : Fin 3)
            simpa [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
          rw [hd, zero_mul] at h1
          exact h1
        · have h0 : 0 = d j * (P.col j) 0 := by
            have h := congrFun (hcol_eq j) (0 : Fin 3)
            simpa [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
          exact (mul_eq_zero.mp h0.symm).resolve_left hd
      simpa [Matrix.col] using hv0
    have hdet0 : P.det = 0 := by
      simp only [Matrix.det_fin_three]
      simp [hrow0]
    exact (isUnit_iff_ne_zero.mp hPdetUnit) hdet0
  · have hHer : matB.IsHermitian := by
      rw [Matrix.IsHermitian]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matB, Matrix.conjTranspose_apply]
    let U : Matrix (Fin 3) (Fin 3) ℝ := hHer.eigenvectorUnitary
    have hUorth : Uᵀ * U = 1 := by
      have hstar : star (hHer.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) *
          (hHer.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hHer.eigenvectorUnitary.2
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hstar
    have hdetU : IsUnit U.det := by
      have h := congrArg Matrix.det hUorth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact isUnit_iff_ne_zero.mpr (by intro hz; rw [hz, zero_mul] at h; exact zero_ne_one h)
    have hUinv : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hUorth
    let d : Fin 3 → ℝ := hHer.eigenvalues
    have hspec : matB = U * Matrix.diagonal d * Uᵀ := by
      simpa [U, d, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Function.comp_def] using hHer.spectral_theorem
    refine ⟨U, (Matrix.isUnit_iff_isUnit_det U).mpr hdetU, d, ?_⟩
    rw [hUinv]
    calc Uᵀ * matB * U
        = Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U := by conv_lhs => rw [hspec]
      _ = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hUorth, Matrix.one_mul, Matrix.mul_one]
  · refine isDiagonalizable_of_eigenbasis matC !![1, 0, 0; 0, 1, 0; 1, 2, 1] ![0, 0, -1] ?_ ?_
    · norm_num [Matrix.det_fin_three]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [matC, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]
  · refine isDiagonalizable_of_eigenbasis matD !![1, 0, 0; 0, 1, 0; 0, -1, 1] ![0, 1, 2] ?_ ?_
    · norm_num [Matrix.det_fin_three]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [matD, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]

end

end awesome_exams.ma103.final.y2024_spring.p1_4
