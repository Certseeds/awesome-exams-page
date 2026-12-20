module

public import awesome_exams.ma103.final.y2022_fall.p2_5.statement
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.CategoryTheory.Category.Init
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p2_5

open scoped Matrix

public section

private lemma permMatrix_apply (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    Equiv.Perm.permMatrix ℝ σ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma permMatrix_orth (σ : Equiv.Perm (Fin 4)) :
    (Equiv.Perm.permMatrix ℝ σ)ᵀ * Equiv.Perm.permMatrix ℝ σ = 1 := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := Equiv.Perm.permMatrix ℝ σ
  have htrans : Pᵀ = Equiv.Perm.permMatrix ℝ σ⁻¹ := by
    change (Equiv.Perm.permMatrix ℝ σ)ᵀ = Equiv.Perm.permMatrix ℝ σ⁻¹
    exact Matrix.transpose_permMatrix (R := ℝ) (σ := σ)
  calc Pᵀ * P = Equiv.Perm.permMatrix ℝ σ⁻¹ * Equiv.Perm.permMatrix ℝ σ := by rw [htrans]
    _ = Equiv.Perm.permMatrix ℝ (σ * σ⁻¹) := by
          rw [Matrix.permMatrix_mul]
    _ = 1 := by
          rw [mul_inv_cancel σ, Matrix.permMatrix_one]

theorem p2_5 : p2_5_stmt := by
  intro A hA hA2A hrank
  have hHer : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    simpa using hA
  let U : Matrix (Fin 4) (Fin 4) ℝ := hHer.eigenvectorUnitary
  have hUorth' : Uᵀ * U = 1 := by
    have hstar : star (hHer.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ) *
        (hHer.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hHer.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hstar
  have hUorth'' : U * Uᵀ = 1 := (mul_eq_one_comm.mp hUorth')
  have hUdet : U.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hUorth'
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, h0] at h
    simp at h
  let d : Fin 4 → ℝ := fun i => hHer.eigenvalues i
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d
  have hspec : A = U * D * Uᵀ := by
    have h := hHer.spectral_theorem
    simpa [U, D, d, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Function.comp_def] using h
  have hdiag : Uᵀ * A * U = D := by
    rw [hspec]
    calc Uᵀ * (U * D * Uᵀ) * U = (Uᵀ * U) * D * (Uᵀ * U) := by
          noncomm_ring
      _ = D := by rw [hUorth', Matrix.one_mul, Matrix.mul_one]
  have hAU : A * U = U * D := by
    calc A * U = 1 * A * U := by rw [Matrix.one_mul]
      _ = (U * Uᵀ) * A * U := by rw [hUorth'']
      _ = U * (Uᵀ * A * U) := by noncomm_ring
      _ = U * D := by rw [hdiag]
  have hA2U : A ^ 2 * U = U * (D * D) := by
    calc A ^ 2 * U = (A * A) * U := by rw [pow_two]
      _ = A * (A * U) := by rw [Matrix.mul_assoc]
      _ = A * (U * D) := by rw [hAU]
      _ = (A * U) * D := by rw [← Matrix.mul_assoc]
      _ = (U * D) * D := by rw [hAU]
      _ = U * (D * D) := by rw [Matrix.mul_assoc]
  have hDeq : D * D + D = 0 := by
    have hsum : (A ^ 2 + A) * U = 0 := by rw [hA2A, Matrix.zero_mul]
    rw [Matrix.add_mul, hA2U, hAU] at hsum
    have h : U * (D * D + D) = 0 := by
      rw [Matrix.mul_add, hsum]
    have h2 := congrArg (fun M => Uᵀ * M) h
    rw [Matrix.mul_zero, ← Matrix.mul_assoc, hUorth', Matrix.one_mul] at h2
    exact h2
  have hd_pm : ∀ i : Fin 4, d i = 0 ∨ d i = -1 := by
    intro i
    have hdiagEq : Matrix.diagonal (fun k => d k * d k + d k) = 0 := by
      calc Matrix.diagonal (fun k => d k * d k + d k)
          = Matrix.diagonal (fun k => d k * d k) + Matrix.diagonal d := by
              ext a b
              by_cases h : a = b <;> simp [h]
        _ = D * D + D := by
              rw [show Matrix.diagonal (fun k => d k * d k) =
                Matrix.diagonal d * Matrix.diagonal d from by
                  rw [Matrix.diagonal_mul_diagonal]]
        _ = 0 := hDeq
    have h := congrFun (congrFun hdiagEq i) i
    have hdi : d i * d i + d i = 0 := by
      simpa [Matrix.diagonal_apply] using h
    have hfac : d i * (d i + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hrankA : A.rank = D.rank := by
    have hAeq : A = (U * D) * Uᵀ := by
      calc A = A * 1 := by rw [Matrix.mul_one]
        _ = A * (U * Uᵀ) := by rw [hUorth'']
        _ = (A * U) * Uᵀ := by rw [Matrix.mul_assoc]
        _ = (U * D) * Uᵀ := by rw [hAU]
    rw [hAeq]
    have hUdetT : Uᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hUdet
    have h1 : ((U * D) * Uᵀ).rank = (U * D).rank :=
      Matrix.rank_mul_eq_left_of_det_ne_zero Uᵀ (U * D) hUdetT
    have h2 : (U * D).rank = D.rank :=
      Matrix.rank_mul_eq_right_of_det_ne_zero U D hUdet
    rw [h1, h2]
  have hrankD : D.rank = 3 := by
    rw [← hrankA, hrank]
  have hcard : Fintype.card {i : Fin 4 // d i ≠ 0} = 3 := by
    have h := Matrix.rank_diagonal d
    rw [← h]
    exact hrankD
  have hfilter : (Finset.univ.filter (fun i : Fin 4 => d i ≠ 0)).card = 3 := by
    simpa [Fintype.card_subtype] using hcard
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
    (p := fun i : Fin 4 => d i ≠ 0)
  have huniv : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
  have hzero_filter : (Finset.univ.filter (fun i : Fin 4 => ¬ d i ≠ 0)).card = 1 := by
    omega
  have hzero_filter' : (Finset.univ.filter (fun i : Fin 4 => d i = 0)).card = 1 := by
    have hsame : (Finset.univ.filter (fun i : Fin 4 => ¬ d i ≠ 0)) =
        Finset.univ.filter (fun i : Fin 4 => d i = 0) := by
      ext i
      by_cases h : d i = 0 <;> simp [h]
    rwa [hsame] at hzero_filter
  obtain ⟨z, hzset⟩ := Finset.card_eq_one.mp hzero_filter'
  have hdz : d z = 0 := by
    have hzmem : z ∈ Finset.univ.filter (fun i : Fin 4 => d i = 0) := by
      rw [hzset]
      simp
    simpa using hzmem
  have hz_unique : ∀ i : Fin 4, d i = 0 → i = z := by
    intro i hi
    have himem : i ∈ Finset.univ.filter (fun i : Fin 4 => d i = 0) := by
      simp [hi]
    rw [hzset] at himem
    simpa using himem
  have hd_other : ∀ i : Fin 4, i ≠ z → d i = -1 := by
    intro i hiz
    rcases hd_pm i with h0 | hm
    · exact absurd (hz_unique i h0) hiz
    · exact hm
  let nd : Fin 4 → ℝ := fun i => if i = 3 then 0 else -1
  have hdiagAns : diagAns = Matrix.diagonal nd := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagAns, nd]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (3 : Fin 4) z
  let P : Matrix (Fin 4) (Fin 4) ℝ := Equiv.Perm.permMatrix ℝ σ
  have hPorth : Pᵀ * P = 1 := permMatrix_orth σ
  have hPdet : P.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hPorth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, h0] at h
    simp at h
  have hdσ : ∀ i : Fin 4, d i = nd (σ i) := by
    intro i
    by_cases hiz : i = z
    · subst hiz
      have hσ : σ i = 3 := Equiv.swap_apply_right (3 : Fin 4) i
      rw [hσ]
      have hnd3 : nd 3 = 0 := by simp [nd]
      rw [hdz, hnd3]
    · by_cases hi3 : i = 3
      · subst hi3
        have hz3 : z ≠ 3 := by
          intro h
          exact hiz h.symm
        have hσ : σ 3 = z := Equiv.swap_apply_left (3 : Fin 4) z
        rw [hσ]
        have hndz : nd z = -1 := by simp [nd, hz3]
        rw [hd_other 3 hiz, hndz]
      · have hσ : σ i = i := Equiv.swap_apply_of_ne_of_ne hi3 hiz
        rw [hσ]
        have hndi : nd i = -1 := by simp [nd, hi3]
        rw [hd_other i hiz, hndi]
  have hDP : D * P = P * diagAns := by
    ext i j
    rw [hdiagAns]
    rw [show D = Matrix.diagonal d from rfl]
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hPij : P i j = if σ i = j then 1 else 0 := by
      unfold P
      exact permMatrix_apply σ i j
    rw [hPij]
    by_cases h : σ i = j
    · have hd := hdσ i
      rw [h] at hd
      simpa [h] using hd
    · simp [h]
  refine ⟨U * P, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero hUdet hPdet
  · calc A * (U * P) = (A * U) * P := by rw [Matrix.mul_assoc]
      _ = (U * D) * P := by rw [hAU]
      _ = U * (D * P) := by rw [Matrix.mul_assoc]
      _ = U * (P * diagAns) := by rw [hDP]
      _ = (U * P) * diagAns := by rw [Matrix.mul_assoc]

end

end awesome_exams.ma103.final.y2022_fall.p2_5
