module

public import awesome_exams.ma103.final.y2024_spring.p1_4.statement

import Mathlib.Analysis.Normed.Field.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p1_4

open scoped Matrix

public section

theorem p1_4 : p1_4_stmt := by
  rintro ⟨P, hPunit, d, hPDP⟩
  have hPdetUnit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hPunit
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdetUnit
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdetUnit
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
  have hcol_ne : ∀ j : Fin 3, P.col j ≠ 0 := by
    intro j hzero
    have he : (Pi.single j (1 : ℝ) : Fin 3 → ℝ) = 0 := by
      calc
        (Pi.single j (1 : ℝ) : Fin 3 → ℝ)
            = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j (1 : ℝ) := by
                rw [Matrix.one_mulVec]
        _ = (P⁻¹ * P) *ᵥ Pi.single j (1 : ℝ) := by rw [hPinvP]
        _ = P⁻¹ *ᵥ (P *ᵥ Pi.single j (1 : ℝ)) := by rw [Matrix.mulVec_mulVec]
        _ = P⁻¹ *ᵥ P.col j := by rw [Matrix.mulVec_single_one]
        _ = P⁻¹ *ᵥ (0 : Fin 3 → ℝ) := by rw [hzero]
        _ = 0 := by rw [Matrix.mulVec_zero]
    have h1 : (Pi.single j (1 : ℝ) : Fin 3 → ℝ) j = 1 := Pi.single_eq_same ..
    rw [he] at h1
    simp at h1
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

end

end awesome_exams.ma103.final.y2024_spring.p1_4
