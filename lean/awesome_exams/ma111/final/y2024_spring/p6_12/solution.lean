module

public import awesome_exams.ma111.final.y2024_spring.p6_12.statement


import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.dupNamespace false
set_option linter.flexible false

open scoped Matrix

namespace awesome_exams.ma111.final.y2024_spring.p6_12

open awesome_exams.ma111.final.y2024_spring.p6

public section

private lemma exp_diagonal_complex (v : Fin 2 → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun i => Complex.exp (v i)) := by
  rw [Matrix.exp_diagonal, Pi.exp_def]
  apply Matrix.diagonal_eq_diagonal_iff.mpr
  intro i
  rw [← Complex.exp_eq_exp_ℂ]

private lemma sandwich {P Q X : Matrix (Fin 2) (Fin 2) ℂ} (h : Q * P = 1) :
    Q * (P * X * Q) * P = X := by
  calc Q * (P * X * Q) * P = (Q * P) * X * (Q * P) := by noncomm_ring
    _ = X := by rw [h, Matrix.one_mul, Matrix.mul_one]

private lemma exp_diagonal_pair (a b : ℂ) :
    NormedSpace.exp (Matrix.diagonal ![a, b]) = Matrix.diagonal ![Complex.exp a, Complex.exp b] := by
  rw [Matrix.exp_diagonal, Pi.exp_def]
  apply Matrix.diagonal_eq_diagonal_iff.mpr
  intro i
  fin_cases i
  · simp
    rw [← Complex.exp_eq_exp_ℂ]
  · simp
    rw [← Complex.exp_eq_exp_ℂ]

private lemma exp_smul_one (a : ℂ) :
    NormedSpace.exp (a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = Complex.exp a • 1 := by
  rw [Matrix.smul_one_eq_diagonal, exp_diagonal_complex, ← Matrix.smul_one_eq_diagonal]

private lemma commute_smul_one (a : ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) N := by
  rw [← Algebra.algebraMap_eq_smul_one a]
  exact Algebra.commute_algebraMap_left a N

private lemma exp_sq_zero (N : Matrix (Fin 2) (Fin 2) ℂ) (hN : N ^ 2 = 0) :
    NormedSpace.exp N = 1 + N := by
  rw [NormedSpace.exp_eq_tsum_rat]
  simp only
  rw [tsum_eq_sum (s := Finset.range 2) ?_]
  · simp [Finset.sum_range_succ, Nat.factorial]
  · intro n hn
    rw [Finset.mem_range] at hn
    have h2 : 2 ≤ n := by omega
    rw [pow_eq_zero_of_le h2 hN, smul_zero]

private lemma exp_smul_one_add_nilpotent (a : ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) (hN : N ^ 2 = 0) :
    NormedSpace.exp (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + N) =
      Complex.exp a • 1 + Complex.exp a • N := by
  rw [Matrix.exp_add_of_commute (a • 1) N (commute_smul_one a N), exp_smul_one a, exp_sq_zero N hN]
  rw [Matrix.smul_mul, Matrix.one_mul, smul_add]

private noncomputable def S_of (v w : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![v 0, w 0; v 1, w 1]

private lemma exists_eigenvector (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (lam : ℂ) (v : Fin 2 → ℂ), v ≠ 0 ∧ B *ᵥ v = lam • v := by
  have hdeg : B.charpoly.degree ≠ 0 := by
    have hnd : B.charpoly.natDegree = 2 := by
      simp
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic B).ne_zero, hnd]
    norm_num
  obtain ⟨lam, hlamroot⟩ := IsAlgClosed.exists_root B.charpoly hdeg
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hlamroot
  obtain ⟨v, hvne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hlamroot
  refine ⟨lam, v, hvne, ?_⟩
  have hscalar : Matrix.scalar (Fin 2) lam = lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [hscalar, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
  exact (sub_eq_zero.mp hv).symm

private lemma mul_S_of {B : Matrix (Fin 2) (Fin 2) ℂ} {v w : Fin 2 → ℂ} {lam d : ℂ}
    (hv : B *ᵥ v = lam • v) (hw : B *ᵥ w = d • w) :
    B * S_of v w = S_of v w * Matrix.diagonal ![lam, d] := by
  have hv0 : B 0 0 * v 0 + B 0 1 * v 1 = lam * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul] using congrFun hv 0
  have hv1 : B 1 0 * v 0 + B 1 1 * v 1 = lam * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul] using congrFun hv 1
  have hw0 : B 0 0 * w 0 + B 0 1 * w 1 = d * w 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul] using congrFun hw 0
  have hw1 : B 1 0 * w 0 + B 1 1 * w 1 = d * w 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul] using congrFun hw 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S_of, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hv0
  · linear_combination hw0
  · linear_combination hv1
  · linear_combination hw1

private lemma mul_S_gen {B : Matrix (Fin 2) (Fin 2) ℂ} {v w : Fin 2 → ℂ} {lam c d : ℂ}
    (hv : B *ᵥ v = lam • v) (hBw : B *ᵥ w = c • v + d • w) :
    B * S_of v w = S_of v w * !![lam, c; 0, d] := by
  have hv0 : B 0 0 * v 0 + B 0 1 * v 1 = lam * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul] using congrFun hv 0
  have hv1 : B 1 0 * v 0 + B 1 1 * v 1 = lam * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul] using congrFun hv 1
  have hw0 : B 0 0 * w 0 + B 0 1 * w 1 = c * v 0 + d * w 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      using congrFun hBw 0
  have hw1 : B 1 0 * w 0 + B 1 1 * w 1 = c * v 1 + d * w 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      using congrFun hBw 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S_of, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hv0
  · linear_combination hw0
  · linear_combination hv1
  · linear_combination hw1

private lemma conj_smul_one (S : Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ) (h : S * S⁻¹ = 1) :
    S * (a • 1) * S⁻¹ = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h]

private lemma conj_smul (S : Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    S * (a • N) * S⁻¹ = a • (S * N * S⁻¹) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma exp_eq_one_forward (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hB : NormedSpace.exp B = 1) :
    ∃ (k1 k2 : ℤ) (S : Matrix (Fin 2) (Fin 2) ℂ),
      IsUnit S.det ∧ B = S * diagLog k1 k2 * S⁻¹ := by
  by_cases hscalar : ∃ a : ℂ, B = a • 1
  · rcases hscalar with ⟨a, rfl⟩
    rw [exp_smul_one] at hB
    have he : Complex.exp a = 1 := by
      have h := congrFun (congrFun hB 0) 0
      simpa using h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
    have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (by simp)
    have hdiag : diagLog k k = a • 1 := by
      rw [Matrix.smul_one_eq_diagonal]
      unfold diagLog
      apply Matrix.diagonal_eq_diagonal_iff.mpr
      intro i
      fin_cases i <;> simp <;> rw [hk] <;> ring
    refine ⟨k, k, 1, by simp, ?_⟩
    rw [Matrix.one_mul, h1inv, Matrix.mul_one]
    exact hdiag.symm
  · push Not at hscalar
    obtain ⟨lam, v, hvne, hv⟩ := exists_eigenvector B
    have main : ∀ (w : Fin 2 → ℂ) (c d : ℂ),
        (S_of v w).det ≠ 0 →
        B *ᵥ w = c • v + d • w →
        ∃ (k1 k2 : ℤ) (S : Matrix (Fin 2) (Fin 2) ℂ),
          IsUnit S.det ∧ B = S * diagLog k1 k2 * S⁻¹ := by
      intro w c d hdet hBw
      have hdetunit : IsUnit (S_of v w).det := isUnit_iff_ne_zero.mpr hdet
      have hSS : S_of v w * (S_of v w)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetunit
      have hSinvS : (S_of v w)⁻¹ * S_of v w = 1 := Matrix.nonsing_inv_mul _ hdetunit
      have hSunit : IsUnit (S_of v w) := (Matrix.isUnit_iff_isUnit_det _).mpr hdetunit
      have hBS : B * S_of v w = S_of v w * !![lam, c; 0, d] := mul_S_gen hv hBw
      have hBform : B = S_of v w * !![lam, c; 0, d] * (S_of v w)⁻¹ := by
        calc B = B * 1 := (Matrix.mul_one B).symm
          _ = B * (S_of v w * (S_of v w)⁻¹) := by rw [hSS]
          _ = (B * S_of v w) * (S_of v w)⁻¹ := by rw [Matrix.mul_assoc]
          _ = (S_of v w * !![lam, c; 0, d]) * (S_of v w)⁻¹ := by rw [hBS]
          _ = S_of v w * !![lam, c; 0, d] * (S_of v w)⁻¹ := rfl
      by_cases hd : d = lam
      · subst d
        set N' : Matrix (Fin 2) (Fin 2) ℂ := !![0, c; 0, 0] with hN'def
        have hC : (!![lam, c; 0, lam] : Matrix (Fin 2) (Fin 2) ℂ) = lam • 1 + N' := by
          rw [hN'def]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, Matrix.add_apply]
        have hN'2 : N' ^ 2 = 0 := by
          rw [hN'def]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
        by_cases hc : c = 0
        · exfalso
          apply hscalar lam
          have hC0 : (!![lam, c; 0, lam] : Matrix (Fin 2) (Fin 2) ℂ) = lam • 1 := by
            rw [hC, hN'def, hc]
            ext i j
            fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, Matrix.add_apply]
          rw [hBform, hC0]
          exact conj_smul_one (S_of v w) lam hSS
        · exfalso
          have hexpC : NormedSpace.exp (!![lam, c; 0, lam] : Matrix (Fin 2) (Fin 2) ℂ) =
              Complex.exp lam • 1 + Complex.exp lam • N' := by
            rw [hC]
            exact exp_smul_one_add_nilpotent lam N' hN'2
          have hExpC1 : NormedSpace.exp (!![lam, c; 0, lam] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
            have h := hB
            rw [hBform, Matrix.exp_conj (S_of v w) (!![lam, c; 0, lam]) hSunit] at h
            calc NormedSpace.exp (!![lam, c; 0, lam] : Matrix (Fin 2) (Fin 2) ℂ)
                = (S_of v w)⁻¹ * (S_of v w * NormedSpace.exp (!![lam, c; 0, lam] : Matrix (Fin 2) (Fin 2) ℂ) * (S_of v w)⁻¹) * S_of v w :=
                    (sandwich (P := S_of v w) (Q := (S_of v w)⁻¹)
                      (X := NormedSpace.exp (!![lam, c; 0, lam] : Matrix (Fin 2) (Fin 2) ℂ))
                      hSinvS).symm
              _ = (S_of v w)⁻¹ * 1 * S_of v w := by rw [h]
              _ = 1 := by rw [Matrix.mul_one, hSinvS]
          rw [hexpC] at hExpC1
          have he0 : Complex.exp lam = 0 := by
            by_contra he
            have hN'eq : N' = (-(Complex.exp lam - 1) / Complex.exp lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
              have h1 : Complex.exp lam • N' = (1 - Complex.exp lam) • 1 := by
                rw [sub_smul, one_smul]
                calc Complex.exp lam • N' = (Complex.exp lam • N' + Complex.exp lam • 1) - Complex.exp lam • 1 := by abel
                  _ = 1 - Complex.exp lam • 1 := by rw [add_comm, hExpC1]
              calc N' = (Complex.exp lam)⁻¹ • (Complex.exp lam • N') := by
                       rw [smul_smul, inv_mul_cancel₀ he, one_smul]
                _ = (Complex.exp lam)⁻¹ • ((1 - Complex.exp lam) • 1) := by rw [h1]
                _ = (-(Complex.exp lam - 1) / Complex.exp lam) • 1 := by
                       rw [smul_smul]; congr 1; field_simp; ring
            have hN'scalar : ∀ s : ℂ, N' ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
              intro s hs
              have h01 := congrFun (congrFun hs 0) 1
              simp [hN'def, Matrix.smul_apply] at h01
              exact hc h01
            exact hN'scalar _ hN'eq
          have h := hExpC1
          rw [he0] at h
          simp only [zero_smul, zero_add] at h
          exact one_ne_zero h.symm
      · set t : ℂ := c / (d - lam) with ht
        set w' : Fin 2 → ℂ := w + t • v with hw'def
        have hw' : B *ᵥ w' = d • w' := by
          have hdne : d - lam ≠ 0 := sub_ne_zero.mpr hd
          have ht_eq : t * (d - lam) = c := by
            rw [ht]; exact div_mul_cancel₀ c hdne
          have hcoef : c + t * lam = d * t := by
            calc c + t * lam = t * (d - lam) + t * lam := by rw [ht_eq]
              _ = d * t := by ring
          rw [hw'def]
          calc B *ᵥ (w + t • v) = B *ᵥ w + t • (B *ᵥ v) := by
                rw [Matrix.mulVec_add, Matrix.mulVec_smul]
            _ = (c • v + d • w) + t • (lam • v) := by rw [hBw, hv]
            _ = d • (w + t • v) := by
                rw [smul_add, smul_smul, smul_smul]
                calc (c • v + d • w) + (t * lam) • v
                    = (c • v + (t * lam) • v) + d • w := by abel
                  _ = (c + t * lam) • v + d • w := by rw [← add_smul]
                  _ = (d * t) • v + d • w := by rw [hcoef]
                  _ = d • w + (d * t) • v := by abel
        have hdet' : (S_of v w').det ≠ 0 := by
          have heq : (S_of v w').det = (S_of v w).det := by
            simp [S_of, hw'def, Matrix.det_fin_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [heq]; exact hdet
        have hdetunit' : IsUnit (S_of v w').det := isUnit_iff_ne_zero.mpr hdet'
        have hSS' : S_of v w' * (S_of v w')⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetunit'
        have hSinvS' : (S_of v w')⁻¹ * S_of v w' = 1 := Matrix.nonsing_inv_mul _ hdetunit'
        have hBS' : B * S_of v w' = S_of v w' * Matrix.diagonal ![lam, d] := mul_S_of hv hw'
        have hBform' : B = S_of v w' * Matrix.diagonal ![lam, d] * (S_of v w')⁻¹ := by
          calc B = B * 1 := (Matrix.mul_one B).symm
            _ = B * (S_of v w' * (S_of v w')⁻¹) := by rw [hSS']
            _ = (B * S_of v w') * (S_of v w')⁻¹ := by rw [Matrix.mul_assoc]
            _ = (S_of v w' * Matrix.diagonal ![lam, d]) * (S_of v w')⁻¹ := by rw [hBS']
            _ = S_of v w' * Matrix.diagonal ![lam, d] * (S_of v w')⁻¹ := rfl
        have hmexp : NormedSpace.exp B =
            S_of v w' * Matrix.diagonal ![Complex.exp lam, Complex.exp d] * (S_of v w')⁻¹ := by
          rw [hBform']
          rw [Matrix.exp_conj (S_of v w') (Matrix.diagonal ![lam, d])
            ((Matrix.isUnit_iff_isUnit_det _).mpr hdetunit')]
          rw [exp_diagonal_pair]
        have hdiag1 : Matrix.diagonal ![Complex.exp lam, Complex.exp d] = 1 := by
          have h := hB
          rw [hmexp] at h
          calc Matrix.diagonal ![Complex.exp lam, Complex.exp d]
              = (S_of v w')⁻¹ * (S_of v w' * Matrix.diagonal ![Complex.exp lam, Complex.exp d] * (S_of v w')⁻¹) * S_of v w' :=
                  (sandwich (P := S_of v w') (Q := (S_of v w')⁻¹)
                    (X := Matrix.diagonal ![Complex.exp lam, Complex.exp d]) hSinvS').symm
            _ = (S_of v w')⁻¹ * 1 * S_of v w' := by rw [h]
            _ = 1 := by rw [Matrix.mul_one, hSinvS']
        have hel : Complex.exp lam = 1 := by
          have h := congrFun (congrFun hdiag1 0) 0
          simpa using h
        have hed : Complex.exp d = 1 := by
          have h := congrFun (congrFun hdiag1 1) 1
          simpa using h
        obtain ⟨k1, hk1⟩ := Complex.exp_eq_one_iff.mp hel
        obtain ⟨k2, hk2⟩ := Complex.exp_eq_one_iff.mp hed
        have hdiaglog : diagLog k1 k2 = Matrix.diagonal ![lam, d] := by
          apply Matrix.diagonal_eq_diagonal_iff.mpr
          intro i
          fin_cases i
          · simp [hk1]; ring
          · simp [hk2]; ring
        refine ⟨k1, k2, S_of v w', hdetunit', ?_⟩
        rw [hBform', hdiaglog]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro h1
        apply hvne
        funext i
        fin_cases i <;> simp [hv0, h1]
      refine main ![1, 0] (B 1 0 / v 1) (B 0 0) ?_ ?_
      · simp [S_of, Matrix.det_fin_two, hv0]
        exact hv1
      · funext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, hv0]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
          field_simp [hv1]
    · refine main ![0, 1] (B 0 1 / v 0) (B 1 1 - v 1 * B 0 1 / v 0) ?_ ?_
      · simp [S_of, Matrix.det_fin_two]
        exact hv0
      · funext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
          field_simp [hv0]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
          field_simp [hv0]
          ring

private lemma exp_diagLog (k1 k2 : ℤ) : NormedSpace.exp (diagLog k1 k2) = 1 := by
  unfold diagLog
  rw [exp_diagonal_complex]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · rw [Complex.exp_eq_one_iff]
    exact ⟨k1, by ring⟩
  · rw [Complex.exp_eq_one_iff]
    exact ⟨k2, by ring⟩

private lemma exp_eq_one_backward (k1 k2 : ℤ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : IsUnit S.det) :
    NormedSpace.exp (S * diagLog k1 k2 * S⁻¹) = 1 := by
  have hSunit : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr hS
  rw [Matrix.exp_conj S (diagLog k1 k2) hSunit, exp_diagLog k1 k2]
  rw [Matrix.mul_one, Matrix.mul_nonsing_inv S hS]

theorem p6_1 : awesome_exams.ma111.final.y2024_spring.p6.p6_1_stmt := by
  intro B
  constructor
  · intro hB
    exact exp_eq_one_forward B hB
  · rintro ⟨k1, k2, S, hS, rfl⟩
    exact exp_eq_one_backward k1 k2 S hS

private lemma P_det_eq : P.det = 2 * Complex.I := by
  simp [P, Matrix.det_fin_two]
  ring

private lemma P_det_ne_zero : P.det ≠ 0 := by
  rw [P_det_eq]
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero

private lemma P_det_isUnit : IsUnit P.det := isUnit_iff_ne_zero.mpr P_det_ne_zero

private lemma P_isUnit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr P_det_isUnit

private lemma P_mul_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P P_det_isUnit
private lemma P_inv_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P P_det_isUnit

private noncomputable def D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (Complex.I * (θ:ℂ)), Complex.exp (-(Complex.I * (θ:ℂ)))]

private lemma exp_I_mul (θ : ℝ) : Complex.exp (Complex.I * (θ:ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [show Complex.I * (θ:ℂ) = (θ:ℂ) * Complex.I by ring]
  rw [Complex.exp_ofReal_mul_I]

private lemma exp_neg_I_mul (θ : ℝ) : Complex.exp (-(Complex.I * (θ:ℂ))) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [show -(Complex.I * (θ:ℂ)) = ((-θ:ℝ):ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I]
  simp [Real.cos_neg, Real.sin_neg]
  ring

private lemma Aθ_eq_conj (θ : ℝ) : Aθ θ = P * D θ * P⁻¹ := by
  have h : P * D θ = Aθ θ * P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, D, Aθ, exp_I_mul, exp_neg_I_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  calc Aθ θ = Aθ θ * 1 := (Matrix.mul_one _).symm
    _ = Aθ θ * (P * P⁻¹) := by rw [P_mul_inv]
    _ = (Aθ θ * P) * P⁻¹ := by rw [Matrix.mul_assoc]
    _ = (P * D θ) * P⁻¹ := by rw [← h]
    _ = P * D θ * P⁻¹ := rfl

private lemma e1_ne_e2 (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    Complex.exp (Complex.I * (θ:ℂ)) ≠ Complex.exp (-(Complex.I * (θ:ℂ))) := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  apply hs
  rw [Real.sin_eq_zero_iff]
  refine ⟨n, ?_⟩
  have h2 : (2 : ℂ) * Complex.I * (θ:ℂ) = (n:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) := by
    linear_combination hn
  have hc : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have h3 : (θ:ℂ) = (n:ℂ) * (Real.pi:ℂ) := by
    apply mul_left_cancel₀ hc
    calc (2 : ℂ) * Complex.I * (θ:ℂ) = (n:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) := h2
      _ = (2 : ℂ) * Complex.I * ((n:ℂ) * (Real.pi:ℂ)) := by ring
  have h4 : θ = n * Real.pi := by exact_mod_cast h3
  exact h4.symm

private lemma conj_mul_conj {P Q B A : Matrix (Fin 2) (Fin 2) ℂ} (hPQ : P * Q = 1) :
    (Q * B * P) * (Q * A * P) = Q * (B * A) * P := by
  calc (Q * B * P) * (Q * A * P) = Q * B * (P * Q) * A * P := by noncomm_ring
    _ = Q * (B * A) * P := by rw [hPQ, Matrix.mul_one]; noncomm_ring

private lemma eq_diagonal_of_commute_diagonal {a b : ℂ} (hab : a ≠ b)
    (C : Matrix (Fin 2) (Fin 2) ℂ)
    (h : C * Matrix.diagonal ![a, b] = Matrix.diagonal ![a, b] * C) :
    C = Matrix.diagonal ![C 0 0, C 1 1] := by
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [Matrix.mul_apply, Matrix.diagonal_apply] at h01 h10
  have h01' : C 0 1 * (b - a) = 0 := by linear_combination h01
  have h10' : C 1 0 * (a - b) = 0 := by linear_combination h10
  have hC01 : C 0 1 = 0 := (mul_eq_zero.mp h01').resolve_right (sub_ne_zero.mpr hab.symm)
  have hC10 : C 1 0 = 0 := (mul_eq_zero.mp h10').resolve_right (sub_ne_zero.mpr hab)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hC01, hC10]

private lemma exp_logDiag2_zero (θ : ℝ) (k : ℤ) :
    Complex.exp (Complex.I * ((θ:ℂ) + 2 * (Real.pi:ℂ) * (k:ℂ)))
      = Complex.exp (Complex.I * (θ:ℂ)) := by
  have h : Complex.I * ((θ:ℂ) + 2 * (Real.pi:ℂ) * (k:ℂ))
      = Complex.I * (θ:ℂ) + (k:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) := by ring
  rw [h, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩, mul_one]

private lemma exp_logDiag2_one (θ : ℝ) (l : ℤ) :
    Complex.exp (Complex.I * (-(θ:ℂ) + 2 * (Real.pi:ℂ) * (l:ℂ)))
      = Complex.exp (-(Complex.I * (θ:ℂ))) := by
  have h : Complex.I * (-(θ:ℂ) + 2 * (Real.pi:ℂ) * (l:ℂ))
      = -(Complex.I * (θ:ℂ)) + (l:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) := by ring
  rw [h, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨l, rfl⟩, mul_one]

private lemma exp_logDiag2 (θ : ℝ) (k l : ℤ) :
    NormedSpace.exp (logDiag2 θ k l) = D θ := by
  unfold logDiag2 D
  rw [Matrix.exp_diagonal, Pi.exp_def]
  apply Matrix.diagonal_eq_diagonal_iff.mpr
  intro i
  fin_cases i
  · simp
    rw [← Complex.exp_eq_exp_ℂ]
    exact exp_logDiag2_zero θ k
  · simp
    rw [← Complex.exp_eq_exp_ℂ]
    exact exp_logDiag2_one θ l

private lemma mexp_logDiag2 (θ : ℝ) (k l : ℤ) :
    mexp (logDiag2 θ k l) = D θ := by
  unfold mexp
  exact exp_logDiag2 θ k l

private lemma forward_62 (θ : ℝ) (hs : Real.sin θ ≠ 0) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hB : mexp B = Aθ θ) :
    ∃ k l : ℤ, B = P * logDiag2 θ k l * P⁻¹ := by
  have hcommB : Commute B (mexp B) := Commute.exp_right (Commute.refl B)
  have hBA : B * Aθ θ = Aθ θ * B := by
    rw [hB] at hcommB
    exact hcommB
  set C : Matrix (Fin 2) (Fin 2) ℂ := P⁻¹ * B * P with hC
  have hD : D θ = P⁻¹ * Aθ θ * P := by
    rw [Aθ_eq_conj θ]
    exact (sandwich (P := P) (Q := P⁻¹) (X := D θ) P_inv_mul).symm
  have hCD : C * D θ = D θ * C := by
    rw [hC, hD]
    rw [conj_mul_conj (P := P) (Q := P⁻¹) (B := B) (A := Aθ θ) P_mul_inv]
    rw [conj_mul_conj (P := P) (Q := P⁻¹) (B := Aθ θ) (A := B) P_mul_inv]
    rw [hBA]
  have hCdiag : C = Matrix.diagonal ![C 0 0, C 1 1] := by
    apply eq_diagonal_of_commute_diagonal (e1_ne_e2 θ hs)
    simpa [D] using hCD
  have hBform : B = P * Matrix.diagonal ![C 0 0, C 1 1] * P⁻¹ := by
    have h1 : P * (P⁻¹ * B * P) * P⁻¹ = B :=
      sandwich (P := P⁻¹) (Q := P) (X := B) P_mul_inv
    calc B = P * (P⁻¹ * B * P) * P⁻¹ := h1.symm
      _ = P * C * P⁻¹ := by rw [← hC]
      _ = P * Matrix.diagonal ![C 0 0, C 1 1] * P⁻¹ :=
            congrArg (fun M => P * M * P⁻¹) hCdiag
  have hmexpB : mexp B =
      P * Matrix.diagonal ![Complex.exp (C 0 0), Complex.exp (C 1 1)] * P⁻¹ := by
    rw [hBform]
    unfold mexp
    rw [Matrix.exp_conj P (Matrix.diagonal ![C 0 0, C 1 1]) P_isUnit]
    rw [exp_diagonal_pair]
  have hdiagEq : Matrix.diagonal ![Complex.exp (C 0 0), Complex.exp (C 1 1)]
      = Matrix.diagonal ![Complex.exp (Complex.I * (θ:ℂ)), Complex.exp (-(Complex.I * (θ:ℂ)))] := by
    have h := hB
    rw [hmexpB, Aθ_eq_conj θ] at h
    rw [show D θ = Matrix.diagonal
      ![Complex.exp (Complex.I * (θ:ℂ)), Complex.exp (-(Complex.I * (θ:ℂ)))] from rfl] at h
    calc Matrix.diagonal ![Complex.exp (C 0 0), Complex.exp (C 1 1)]
        = P⁻¹ * (P * Matrix.diagonal ![Complex.exp (C 0 0), Complex.exp (C 1 1)] * P⁻¹) * P :=
            (sandwich (P := P) (Q := P⁻¹)
              (X := Matrix.diagonal ![Complex.exp (C 0 0), Complex.exp (C 1 1)]) P_inv_mul).symm
      _ = P⁻¹ * (P * Matrix.diagonal
            ![Complex.exp (Complex.I * (θ:ℂ)), Complex.exp (-(Complex.I * (θ:ℂ)))] * P⁻¹) * P := by
            rw [h]
      _ = Matrix.diagonal
            ![Complex.exp (Complex.I * (θ:ℂ)), Complex.exp (-(Complex.I * (θ:ℂ)))] :=
            sandwich (P := P) (Q := P⁻¹)
              (X := Matrix.diagonal
                ![Complex.exp (Complex.I * (θ:ℂ)), Complex.exp (-(Complex.I * (θ:ℂ)))]) P_inv_mul
  have h0 : Complex.exp (C 0 0) = Complex.exp (Complex.I * (θ:ℂ)) := by
    simpa using (Matrix.diagonal_eq_diagonal_iff.mp hdiagEq) 0
  have h1 : Complex.exp (C 1 1) = Complex.exp (-(Complex.I * (θ:ℂ))) := by
    simpa using (Matrix.diagonal_eq_diagonal_iff.mp hdiagEq) 1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h0
  obtain ⟨l, hl⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
  refine ⟨k, l, ?_⟩
  rw [hBform]
  have hlog : logDiag2 θ k l = Matrix.diagonal ![C 0 0, C 1 1] := by
    unfold logDiag2
    apply Matrix.diagonal_eq_diagonal_iff.mpr
    intro i
    fin_cases i
    · simp
      rw [hk]; ring
    · simp
      rw [hl]; ring
  rw [hlog]

private lemma backward_62 (θ : ℝ) (k l : ℤ) :
    mexp (P * logDiag2 θ k l * P⁻¹) = Aθ θ := by
  unfold mexp
  rw [Matrix.exp_conj P (logDiag2 θ k l) P_isUnit]
  rw [exp_logDiag2 θ k l]
  rw [Aθ_eq_conj θ]

private lemma p6_2_aux (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      mexp B = Aθ θ ↔ ∃ k l : ℤ, B = P * logDiag2 θ k l * P⁻¹ := by
  intro B
  constructor
  · intro hB
    exact forward_62 θ hs B hB
  · rintro ⟨k, l, rfl⟩
    exact backward_62 θ k l

/-- 6-2：设 `θ ∈ ℝ` 且 `sin θ ≠ 0`，`A_θ` 为旋转矩阵；`B` 是 `A_θ` 的对数当且仅当
存在整数 `k, l` 使 `B = P * diag(i(θ+2πk), i(-θ+2πl)) * P⁻¹`。 -/
theorem p6_2 : awesome_exams.ma111.final.y2024_spring.p6.p6_2_stmt := by
  intro θ hs B
  exact p6_2_aux θ hs B

/-- 6-1 与 6-2 的合取。 -/
theorem p6_12 : p6_12_stmt := ⟨p6_1, p6_2⟩

end

end awesome_exams.ma111.final.y2024_spring.p6_12
