module

public import awesome_exams.ma103.final.y2024_spring.p7.statement

import Mathlib.Analysis.Matrix.Order
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p7

open scoped Matrix MatrixOrder

public section

theorem p7_a : p7_a_stmt := by
  intro n A B h
  rcases h with ⟨P, hP, hPAB⟩
  rw [← hPAB, Matrix.trace_conj' hP A]

private lemma posSemidef_of_isPosSemidefinite {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (h : IsPosSemidefinite A) :
    A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    exact h.1
  · intro x
    simpa using h.2 x

private lemma posSemidef_factor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ, A = Cᴴ * C := by
  have hnonneg : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hnonneg
  exact ⟨C, by simpa only [Matrix.star_eq_conjTranspose] using hC⟩

private lemma trace_mul_factor_eq {n : ℕ}
    (C D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace ((Cᴴ * C) * (Dᴴ * D)) =
      Matrix.trace ((D * Cᴴ)ᴴ * (D * Cᴴ)) := by
  have h1 : (D * Cᴴ)ᴴ * (D * Cᴴ) = C * (Dᴴ * D) * Cᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h1]
  exact (Matrix.trace_mul_cycle C (Dᴴ * D) Cᴴ).symm

theorem p7_b : p7_b_stmt := by
  intro n A B hA hB
  have hAps : A.PosSemidef := posSemidef_of_isPosSemidefinite hA
  have hBps : B.PosSemidef := posSemidef_of_isPosSemidefinite hB
  obtain ⟨C, hC⟩ := posSemidef_factor hAps
  obtain ⟨D, hD⟩ := posSemidef_factor hBps
  have htr : Matrix.trace (A * B) =
      Matrix.trace ((D * Cᴴ)ᴴ * (D * Cᴴ)) := by
    rw [hC, hD, trace_mul_factor_eq C D]
  have hPSD : ((D * Cᴴ)ᴴ * (D * Cᴴ)).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self (D * Cᴴ)
  have hnonneg : 0 ≤ Matrix.trace ((D * Cᴴ)ᴴ * (D * Cᴴ)) :=
    Matrix.PosSemidef.trace_nonneg hPSD
  rw [htr]
  exact hnonneg

theorem p7_c : p7_c_stmt := by
  intro n A B hA hB htrace0
  have hAps : A.PosSemidef := posSemidef_of_isPosSemidefinite hA
  have hBps : B.PosSemidef := posSemidef_of_isPosSemidefinite hB
  obtain ⟨C, hC⟩ := posSemidef_factor hAps
  obtain ⟨D, hD⟩ := posSemidef_factor hBps
  have htr_AB : Matrix.trace (A * B) =
      Matrix.trace ((D * Cᴴ)ᴴ * (D * Cᴴ)) := by
    rw [hC, hD, trace_mul_factor_eq C D]
  have htrZ : Matrix.trace ((D * Cᴴ)ᴴ * (D * Cᴴ)) = 0 := by
    rw [← htr_AB]
    exact htrace0
  have hX0 : D * Cᴴ = 0 :=
    (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := D * Cᴴ)).mp htrZ
  have hX0' : C * Dᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hX0
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  rw [hC, hD]
  calc
    (Cᴴ * C) * (Dᴴ * D) = Cᴴ * (C * Dᴴ) * D := by
      simp only [Matrix.mul_assoc]
    _ = Cᴴ * 0 * D := by rw [hX0']
    _ = 0 := by simp

theorem p7 : p7_stmt := ⟨p7_a, p7_b, p7_c⟩

end

end awesome_exams.ma103.final.y2024_spring.p7
