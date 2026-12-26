module

public import awesome_exams.ma103.final.y2022_fall.p1_1.statement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p1_1

open scoped Matrix

public section

theorem p1_1 : p1_1_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A B C hB hC
    have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    have hmul_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBunit
    have hAeq : A = C * B⁻¹ := by
      calc A = A * 1 := by simp
        _ = A * (B * B⁻¹) := by rw [hmul_inv]
        _ = (A * B) * B⁻¹ := by rw [Matrix.mul_assoc]
        _ = C * B⁻¹ := by rw [hC]
    ext v
    simp only [columnSpace, LinearMap.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨B⁻¹ *ᵥ u, ?_⟩
      calc (Matrix.mulVecLin C) (B⁻¹ *ᵥ u)
          = C *ᵥ (B⁻¹ *ᵥ u) := rfl
        _ = (C * B⁻¹) *ᵥ u := by rw [Matrix.mulVec_mulVec]
        _ = A *ᵥ u := by rw [← hAeq]
        _ = (Matrix.mulVecLin A) u := rfl
    · rintro ⟨u, rfl⟩
      refine ⟨B *ᵥ u, ?_⟩
      calc (Matrix.mulVecLin A) (B *ᵥ u)
          = A *ᵥ (B *ᵥ u) := rfl
        _ = (A * B) *ᵥ u := by rw [Matrix.mulVec_mulVec]
        _ = C *ᵥ u := by rw [hC]
        _ = (Matrix.mulVecLin C) u := rfl
  · intro hA
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let C : Matrix (Fin 2) (Fin 2) ℝ := A * B
    have hB : IsInvertibleMat B := by
      unfold IsInvertibleMat
      simp [B, Matrix.det_fin_two]
    have heq := hA 2 A B C hB rfl
    have hmem : (A 0 : Fin 2 → ℝ) ∈ rowSpace A :=
      Submodule.subset_span ⟨0, rfl⟩
    rw [heq] at hmem
    have hzero : ∀ v ∈ rowSpace C, v 0 = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp [C, A, B]
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx]
    have h0 := hzero (A 0) hmem
    simp [A] at h0
  · intro hB
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let C : Matrix (Fin 2) (Fin 2) ℝ := A * B
    have hBinv : IsInvertibleMat B := by
      unfold IsInvertibleMat
      simp [B, Matrix.det_fin_two]
    have heq := hB 2 A B C hBinv rfl
    have hmem : (![(0 : ℝ), 1] : Fin 2 → ℝ) ∈ nullSpace A := by
      change A *ᵥ ![0, 1] = 0
      ext i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq] at hmem
    have h0 : (C *ᵥ ![0, 1]) 0 = 0 := congrFun hmem 0
    have hval : (C *ᵥ ![0, 1]) 0 = 1 := by
      simp [C, A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linarith
  · intro hD
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let C : Matrix (Fin 2) (Fin 2) ℝ := A * B
    have hBinv : IsInvertibleMat B := by
      unfold IsInvertibleMat
      simp [B]
    have heq := hD 2 A B C hBinv rfl
    simp [A, B, C] at heq
    norm_num at heq

end

end awesome_exams.ma103.final.y2022_fall.p1_1
