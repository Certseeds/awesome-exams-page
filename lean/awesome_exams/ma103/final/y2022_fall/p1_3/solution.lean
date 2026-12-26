module

public import awesome_exams.ma103.final.y2022_fall.p1_3.statement
import Mathlib.Analysis.Matrix.Spectrum

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p1_3

open scoped Matrix

public section

theorem p1_3 : p1_3_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A hA
    have hHer : A.IsHermitian := by
      rw [Matrix.IsHermitian]
      simpa using hA
    let U : Matrix (Fin n) (Fin n) ℝ := hHer.eigenvectorUnitary
    have hUorth' : Uᵀ * U = 1 := by
      have hstar : star (hHer.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          (hHer.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hHer.eigenvectorUnitary.2
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hstar
    have hUorth : IsOrthogonal U := hUorth'
    let d : Fin n → ℝ := fun i => hHer.eigenvalues i
    have hspec : A = U * Matrix.diagonal d * Uᵀ := by
      have h := hHer.spectral_theorem
      simpa [U, d, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Function.comp_def] using h
    have hdiag : Uᵀ * A * U = Matrix.diagonal d := by
      rw [hspec]
      calc Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by
            noncomm_ring
        _ = Matrix.diagonal d := by
            rw [hUorth', Matrix.one_mul, Matrix.mul_one]
    exact ⟨U, d, hUorth, hdiag⟩
  · refine ⟨2, le_rfl, (1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.transpose_one, ?_⟩
    rintro ⟨lam, hlinj, hleig⟩
    have heq1 : ∀ i : Fin 2, lam i = 1 := by
      intro i
      obtain ⟨v, hv, hmul⟩ := hleig i
      have hne : ∃ j : Fin 2, v j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (funext hall)
      obtain ⟨j, hj⟩ := hne
      have hj_eq := congrFun hmul j
      simp only [Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hj_eq
      have hsub : (1 - lam i) * v j = 0 := by linarith
      have := (mul_eq_zero.mp hsub).resolve_right hj
      linarith
    have h01 : (0 : Fin 2) = 1 := hlinj ((heq1 0).trans (heq1 1).symm)
    exact absurd h01 (by decide)
  · intro n A hA μ v hv hmul
    let B : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
    have hB : B.IsHermitian := by
      ext i j
      simp only [B, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal]
      exact congrArg Complex.ofReal (congrFun (congrFun hA i) j)
    have hdot_pos : 0 < (star v ⬝ᵥ v).re := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
      have hne : ∃ i : Fin n, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨i₀, hi₀⟩ := hne
      refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
      · simp [Complex.mul_re]; nlinarith
      · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        have := Complex.normSq_pos.mpr hi₀
        rw [Complex.normSq_apply] at this
        linarith
    have hlhs : star v ⬝ᵥ (B *ᵥ v) = μ * (star v ⬝ᵥ v) := by
      rw [hmul, dotProduct_smul, smul_eq_mul]
    have hconj : star (star v ⬝ᵥ (B *ᵥ v)) = star v ⬝ᵥ (B *ᵥ v) := by
      calc star (star v ⬝ᵥ (B *ᵥ v))
          = star (B *ᵥ v) ⬝ᵥ v := by
            simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = (star v ᵥ* Bᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
        _ = (star v ᵥ* B) ⬝ᵥ v := by rw [hB.eq]
        _ = star v ⬝ᵥ (B *ᵥ v) := (Matrix.dotProduct_mulVec (star v) B v).symm
    rw [hlhs, star_mul'] at hconj
    have hvv_conj : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := by
      simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hvv_conj] at hconj
    have hdiff : (star μ - μ) * (star v ⬝ᵥ v) = 0 := by
      rw [sub_mul, sub_eq_zero]
      exact hconj
    have hnorm_ne : star v ⬝ᵥ v ≠ 0 := by
      intro hz; rw [hz, Complex.zero_re] at hdot_pos; exact lt_irrefl 0 hdot_pos
    have hμeq : starRingEnd ℂ μ = μ := by
      simpa [Complex.star_def] using sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hnorm_ne)
    have him := congrArg Complex.im hμeq
    simp only [Complex.conj_im] at him
    linarith
  · let vs : Fin 2 → (Fin 2 → ℝ) := ![![1, 0], ![1, 1]]
    refine ⟨2, le_rfl, (1 : Matrix (Fin 2) (Fin 2) ℝ), vs, ![1, 1], Matrix.transpose_one, ?_, ?_,
      0, 1, by decide, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vs,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero] at h0 h1
      intro i
      fin_cases i
      · change c 0 = 0; linarith
      · change c 1 = 0; linarith
    · intro i
      fin_cases i <;> simp [vs, Matrix.one_mulVec]
    · simp [vs, dotProduct, Fin.sum_univ_two]

end

end awesome_exams.ma103.final.y2022_fall.p1_3
