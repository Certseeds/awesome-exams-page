module

public import awesome_exams.ma103.final.y2024_spring.p1_1.statement

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p1_1

open scoped Matrix

public section

private lemma one_eigenvalue_eq_one {m : ℕ} {μ : ℝ}
    (h : IsEigenvalue (1 : Matrix (Fin m) (Fin m) ℝ) μ) : μ = 1 := by
  rcases h with ⟨v, hv, hmul⟩
  have hvmul : ∀ i, v i = μ * v i := by
    intro i
    have hi := congrFun hmul i
    simpa [Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] using hi
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (funext hcon)
  have hsub : (1 - μ) * v i = 0 := by
    rw [sub_mul, one_mul]
    exact sub_eq_zero.mpr (hvmul i)
  have h1m : 1 - μ = 0 := (mul_eq_zero.mp hsub).resolve_right hi
  linarith

theorem p1_1 : p1_1_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨2, by norm_num, (1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.isSymm_one, ?_⟩
    rintro ⟨e, heinj, heeig⟩
    have h0 : e 0 = 1 := one_eigenvalue_eq_one (heeig 0)
    have h1 : e 1 = 1 := one_eigenvalue_eq_one (heeig 1)
    have h01 : (0 : Fin 2) = 1 := heinj (h0.trans h1.symm)
    exact absurd h01 (by decide)
  · intro m A v₁ v₂ hA hv₁ hv₂
    calc dotProduct v₁ v₂
        = dotProduct (A *ᵥ v₁) v₂ := by rw [hv₁]
      _ = dotProduct (v₁ ᵥ* Aᵀ) v₂ := by rw [Matrix.vecMul_transpose]
      _ = dotProduct (v₁ ᵥ* A) v₂ := by rw [hA.eq]
      _ = dotProduct v₁ (A *ᵥ v₂) := (Matrix.dotProduct_mulVec v₁ A v₂).symm
      _ = dotProduct v₁ 0 := by rw [hv₂]
      _ = 0 := dotProduct_zero v₁
  · intro m A hA
    have hHer : A.IsHermitian := by rw [Matrix.IsHermitian]; simpa using hA.eq
    let U : Matrix (Fin m) (Fin m) ℝ := hHer.eigenvectorUnitary
    have hUorth : Uᵀ * U = 1 := by
      have hstar : star (hHer.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
          (hHer.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hHer.eigenvectorUnitary.2
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hstar
    have hdetU : IsUnit U.det := by
      have h := congrArg Matrix.det hUorth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact isUnit_iff_ne_zero.mpr (by intro hz; rw [hz, zero_mul] at h; exact zero_ne_one h)
    have hUinv : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hUorth
    let d : Fin m → ℝ := hHer.eigenvalues
    have hspec : A = U * Matrix.diagonal d * Uᵀ := by
      simpa [U, d, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Function.comp_def] using hHer.spectral_theorem
    refine ⟨U, d, (Matrix.isUnit_iff_isUnit_det U).mpr hdetU, ?_⟩
    rw [hUinv]
    calc Uᵀ * A * U
        = Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U := by conv_lhs => rw [hspec]
      _ = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hUorth, Matrix.one_mul, Matrix.mul_one]
  · intro m A hA
    have hHer : A.IsHermitian := by rw [Matrix.IsHermitian]; simpa using hA.eq
    let U : Matrix (Fin m) (Fin m) ℝ := hHer.eigenvectorUnitary
    let d : Fin m → ℝ := hHer.eigenvalues
    have hUorth : Uᵀ * U = 1 := by
      have hstar : star (hHer.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
          (hHer.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hHer.eigenvectorUnitary.2
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hstar
    have hdetU : IsUnit U.det := by
      have h := congrArg Matrix.det hUorth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact isUnit_iff_ne_zero.mpr (by intro hz; rw [hz, zero_mul] at h; exact zero_ne_one h)
    have hUinv : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hUorth
    have hspec : A = U * Matrix.diagonal d * Uᵀ := by
      simpa [U, d, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Function.comp_def] using hHer.spectral_theorem
    have hsim : U⁻¹ * A * U = Matrix.diagonal d := by
      rw [hUinv]
      calc Uᵀ * A * U
          = Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U := by conv_lhs => rw [hspec]
        _ = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d := by rw [hUorth, Matrix.one_mul, Matrix.mul_one]
    have hcp : A.charpoly = (Matrix.diagonal d).charpoly := by
      let u : (Matrix (Fin m) (Fin m) ℝ)ˣ := Matrix.nonsingInvUnit U hdetU
      have h2 := Matrix.charpoly_units_conj u⁻¹ A
      rw [← hsim]
      have hval : (u⁻¹).val * A * u.val = U⁻¹ * A * U := by
        simp [u, Matrix.nonsingInvUnit]
      rw [← hval]
      simp
    rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Multiset.card_bind, Function.comp_def, Polynomial.roots_X_sub_C,
        Multiset.card_singleton, Multiset.map_const', Multiset.sum_replicate,
        Finset.card_val, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

end

end awesome_exams.ma103.final.y2024_spring.p1_1
