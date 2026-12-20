module

public import awesome_exams.ma103.final.y2022_fall.p1_1.statement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p1_1

open scoped Matrix

public section

theorem p1_1 : p1_1_stmt := by
  intro n A B C hB hC
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hmul_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBunit
  have hinv_mul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBunit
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

end

end awesome_exams.ma103.final.y2022_fall.p1_1
