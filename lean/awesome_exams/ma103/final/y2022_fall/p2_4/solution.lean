module

public import awesome_exams.ma103.final.y2022_fall.p2_4.statement
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p2_4

open scoped Matrix

public section

private lemma eig_one_coords {x : ℝ} (hx : x ≠ 1) (w : Fin 3 → ℝ)
    (hw : matA x *ᵥ w = w) : w 0 = 0 ∧ w 2 = 0 := by
  have h0 : w 2 = w 0 := by
    have := congrFun hw 0
    simpa [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have h1 : x * w 0 + w 1 + (2 * x - 3) * w 2 = w 1 := by
    have := congrFun hw 1
    simpa [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have h2 : w 0 = w 2 := by
    have := congrFun hw 2
    simpa [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hcoeff : (3 * x - 3) * w 0 = 0 := by
    have h1' : x * w 0 + (2 * x - 3) * w 2 = 0 := by linarith [h1]
    have h2' : w 0 - w 2 = 0 := by linarith [h2]
    linear_combination h1' + (2 * x - 3) * h2' 
  have h3 : 3 * x - 3 ≠ 0 := by
    intro h
    exact hx (by linarith)
  have hw0 : w 0 = 0 := (mul_eq_zero.mp hcoeff).resolve_left h3
  exact ⟨hw0, by rw [h0, hw0]⟩

private lemma pair_injective {j1 j2 : Fin 3} (h : j1 ≠ j2) :
    Function.Injective (![j1, j2] : Fin 2 → Fin 3) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab h
  · exact absurd hab.symm h
  · rfl

theorem p2_4 : p2_4_stmt := by
  intro x
  constructor
  · intro hdiag
    by_contra hx
    unfold IsDiagonalizable3 at hdiag
    obtain ⟨S, d, hSdet, hAS⟩ := hdiag
    have hcols : LinearIndependent ℝ S.col :=
      Matrix.linearIndependent_cols_of_det_ne_zero hSdet
    have hcol_ne : ∀ j : Fin 3, S.col j ≠ 0 := fun j =>
      LinearIndependent.ne_zero j hcols
    have hAcol : ∀ j : Fin 3, matA x *ᵥ S.col j = d j • S.col j := by
      intro j
      ext i
      have h := congrFun (congrFun hAS i) j
      rw [Matrix.mul_diagonal] at h
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      rw [h]
      ring
    have hd_pm : ∀ j : Fin 3, d j = 1 ∨ d j = -1 := by
      intro j
      have hw0 : S 2 j = d j * S 0 j := by
        have := congrFun (hAcol j) 0
        simpa [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      have hw1 : x * S 0 j + S 1 j + (2 * x - 3) * S 2 j = d j * S 1 j := by
        have := congrFun (hAcol j) 1
        simpa [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      have hw2 : S 0 j = d j * S 2 j := by
        have := congrFun (hAcol j) 2
        simpa [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      by_cases hs0 : S 0 j = 0
      · have hs2 : S 2 j = 0 := by rw [hw0, hs0, mul_zero]
        have hs1ne : S 1 j ≠ 0 := by
          intro hs1
          apply hcol_ne j
          ext i
          fin_cases i <;> simp [Matrix.col_apply, hs0, hs1, hs2]
        have hw1' : S 1 j = d j * S 1 j := by simpa [hs0, hs2] using hw1
        have hsub : (1 - d j) * S 1 j = 0 := by linear_combination hw1' 
        have : 1 - d j = 0 := (mul_eq_zero.mp hsub).resolve_right hs1ne
        exact Or.inl (by linarith)
      · have hw0' : S 2 j = d j * S 0 j := hw0
        have hw2' : S 0 j = d j * S 2 j := hw2
        have hsub : (1 - d j ^ 2) * S 0 j = 0 := by
          linear_combination hw2' + d j * hw0'
        have : 1 - d j ^ 2 = 0 := (mul_eq_zero.mp hsub).resolve_right hs0
        have hsq : d j ^ 2 = 1 := by linarith
        exact sq_eq_one_iff.mp hsq
    have htrace : (matA x).trace = (Matrix.diagonal d).trace := by
      have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hSdet
      have hinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSunit
      have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSunit
      have hAeq : matA x = S * Matrix.diagonal d * S⁻¹ := by
        calc matA x = matA x * 1 := by rw [Matrix.mul_one]
          _ = matA x * (S * S⁻¹) := by rw [hSSinv]
          _ = (matA x * S) * S⁻¹ := by rw [Matrix.mul_assoc]
          _ = (S * Matrix.diagonal d) * S⁻¹ := by rw [hAS]
      calc (matA x).trace = (S * Matrix.diagonal d * S⁻¹).trace := by rw [hAeq]
        _ = (S⁻¹ * (S * Matrix.diagonal d)).trace := by
              rw [Matrix.trace_mul_comm (S * Matrix.diagonal d) S⁻¹]
        _ = ((S⁻¹ * S) * Matrix.diagonal d).trace := by rw [← Matrix.mul_assoc]
        _ = (Matrix.diagonal d).trace := by rw [hinv_mul, Matrix.one_mul]
    have hsum : d 0 + d 1 + d 2 = 1 := by
      rw [Matrix.trace_diagonal] at htrace
      have htA : (matA x).trace = 1 := by
        simp [matA, Matrix.trace, Fin.sum_univ_three]
      rw [htA, Fin.sum_univ_three] at htrace
      linarith
    have htwo : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧ d j1 = 1 ∧ d j2 = 1 := by
      rcases hd_pm 0 with h0 | h0 <;>
        rcases hd_pm 1 with h1 | h1 <;>
        rcases hd_pm 2 with h2 | h2
      · exfalso; rw [h0, h1, h2] at hsum; norm_num at hsum
      · exact ⟨0, 1, by decide, h0, h1⟩
      · exact ⟨0, 2, by decide, h0, h2⟩
      · exfalso; rw [h0, h1, h2] at hsum; norm_num at hsum
      · exact ⟨1, 2, by decide, h1, h2⟩
      · exfalso; rw [h0, h1, h2] at hsum; norm_num at hsum
      · exfalso; rw [h0, h1, h2] at hsum; norm_num at hsum
      · exfalso; rw [h0, h1, h2] at hsum; norm_num at hsum
    obtain ⟨j1, j2, hj12, hdj1, hdj2⟩ := htwo
    let u : Fin 3 → ℝ := S.col j1
    let v : Fin 3 → ℝ := S.col j2
    have hlin_pair : LinearIndependent ℝ ![u, v] := by
      have hf : Function.Injective (![j1, j2] : Fin 2 → Fin 3) := pair_injective hj12
      have hcomp := hcols.comp (![j1, j2] : Fin 2 → Fin 3) hf
      have hfam : (S.col ∘ (![j1, j2] : Fin 2 → Fin 3)) = ![u, v] := by
        funext k
        fin_cases k <;> rfl
      rw [hfam] at hcomp
      exact hcomp
    have hu_eig : matA x *ᵥ u = u := by
      have h := hAcol j1
      have hu : S.col j1 = u := rfl
      rw [← hu, h, hdj1]
      simp
    have hv_eig : matA x *ᵥ v = v := by
      have h := hAcol j2
      have hv : S.col j2 = v := rfl
      rw [← hv, h, hdj2]
      simp
    have hu0 := (eig_one_coords hx u hu_eig).1
    have hu2 := (eig_one_coords hx u hu_eig).2
    have hv0 := (eig_one_coords hx v hv_eig).1
    have hv2 := (eig_one_coords hx v hv_eig).2
    have hcomb : (v 1) • u + (-(u 1)) • v = 0 := by
      ext i
      fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, hu0, hu2, hv0, hv2]
      ring
    have hcoef := (LinearIndependent.pair_iff.mp hlin_pair) (v 1) (-(u 1)) hcomb
    have hv1 : v 1 = 0 := hcoef.1
    have hu1 : u 1 = 0 := by linarith [hcoef.2]
    have hu_zero : u = 0 := by
      ext i
      fin_cases i <;> simp [hu0, hu1, hu2]
    exact hcol_ne j1 hu_zero
  · intro hx
    subst hx
    let S0 : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1, 0, 1; 0, 1, -1; 1, 0, -1]
    refine ⟨S0, ![1, 1, -1], ?_, ?_⟩
    · norm_num [S0, Matrix.det_fin_three]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [S0, matA, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three] <;>
        norm_num

end

end awesome_exams.ma103.final.y2022_fall.p2_4
