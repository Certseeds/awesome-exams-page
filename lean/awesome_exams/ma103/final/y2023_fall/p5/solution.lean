module

public import awesome_exams.ma103.final.y2023_fall.p5.statement
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2023_fall.p5

open scoped Matrix

public section

/-! ### 5-a: Hermitian -/

theorem p5_a : p5_a_stmt := by
  unfold p5_a_stmt
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [matA, Complex.conj_I]

/-! ### 5-b: eigenvalues and eigenvectors -/

private lemma mulVec_matA_zero (x : Fin 3 → ℂ) :
    (Matrix.mulVec matA x) 0 = -Complex.I * x 1 := by
  simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma mulVec_matA_one (x : Fin 3 → ℂ) :
    (Matrix.mulVec matA x) 1 =
      Complex.I * x 0 + x 1 + Complex.I * x 2 := by
  simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma mulVec_matA_two (x : Fin 3 → ℂ) :
    (Matrix.mulVec matA x) 2 = -Complex.I * x 1 := by
  simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma mulVec_evec0 : Matrix.mulVec matA evec0 = 0 := by
  funext i
  fin_cases i <;> simp [evec0, mulVec_matA_zero, mulVec_matA_one, mulVec_matA_two]

private lemma mulVec_evecNeg1 :
    Matrix.mulVec matA evecNeg1 = (-1 : ℂ) • evecNeg1 := by
  funext i
  fin_cases i <;>
    simp [evecNeg1, mulVec_matA_zero, mulVec_matA_one, mulVec_matA_two,
      Pi.smul_apply, smul_eq_mul]

private lemma mulVec_evec2 :
    Matrix.mulVec matA evec2 = (2 : ℂ) • evec2 := by
  funext i
  fin_cases i
  · simp [evec2, mulVec_matA_zero]; ring_nf; simp [Complex.I_sq]
  · simp [evec2, mulVec_matA_one]; ring
  · simp [evec2, mulVec_matA_two]; ring_nf; simp [Complex.I_sq]

private lemma evec0_ne : evec0 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [evec0] at h0

private lemma evecNeg1_ne : evecNeg1 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [evecNeg1] at h0

private lemma evec2_ne : evec2 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [evec2] at h0

private lemma matA_eigen_iff (lam : ℂ) (x : Fin 3 → ℂ) (hx_ne : x ≠ 0) :
    (Matrix.mulVec matA x = lam • x ↔
      (lam = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ x = c • evec0) ∨
      (lam = -1 ∧ ∃ c : ℂ, c ≠ 0 ∧ x = c • evecNeg1) ∨
      (lam = 2 ∧ ∃ c : ℂ, c ≠ 0 ∧ x = c • evec2)) := by
  constructor
  · intro h_eq
    have hx_apply : ∀ i : Fin 3, (Matrix.mulVec matA x) i = lam * x i := by
      intro i
      have := congrFun h_eq i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    have e0 : -Complex.I * x 1 = lam * x 0 := by
      have := hx_apply 0
      rwa [mulVec_matA_zero] at this
    have e1 : Complex.I * x 0 + x 1 + Complex.I * x 2 = lam * x 1 := by
      have := hx_apply 1
      rwa [mulVec_matA_one] at this
    have e2 : -Complex.I * x 1 = lam * x 2 := by
      have := hx_apply 2
      rwa [mulVec_matA_two] at this
    by_cases hlam0 : lam = 0
    · rw [hlam0] at e0 e1 e2
      have hx1 : x 1 = 0 := by
        have h0' : -Complex.I * x 1 = 0 := by simpa using e0
        rcases mul_eq_zero.mp h0' with h | h
        · exact absurd h (by simp [Complex.I_ne_zero])
        · exact h
      have h1' : Complex.I * x 0 + Complex.I * x 2 = 0 := by
        simpa [hx1] using e1
      have hsum : x 0 + x 2 = 0 := by
        have hmul : Complex.I * (x 0 + x 2) = 0 := by
          calc Complex.I * (x 0 + x 2)
              = Complex.I * x 0 + Complex.I * x 2 := by ring
            _ = 0 := h1'
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd h Complex.I_ne_zero
        · exact h
      have hx2 : x 2 = -x 0 := by
        calc x 2 = -x 0 + (x 0 + x 2) := by ring
          _ = -x 0 := by rw [hsum, add_zero]
      have hx0_ne : x 0 ≠ 0 := by
        intro h0
        have hx2z : x 2 = 0 := by rw [hx2, h0]; ring
        apply hx_ne
        funext i
        fin_cases i
        · exact h0
        · exact hx1
        · exact hx2z
      refine Or.inl ⟨hlam0, x 0, hx0_ne, ?_⟩
      funext i
      fin_cases i
      · simp [evec0]
      · simp [evec0, hx1]
      · simp [evec0, hx2]
    · have hx0_eq_x2 : x 0 = x 2 := by
        have hdiff : lam * x 0 = lam * x 2 := by
          rw [← e0]
          exact e2
        exact mul_left_cancel₀ hlam0 hdiff
      have hx2 : x 2 = x 0 := hx0_eq_x2.symm
      have hx1_eq : x 1 = Complex.I * lam * x 0 := by
        have hmul : Complex.I * (-Complex.I * x 1) =
            Complex.I * lam * x 0 := by
          calc Complex.I * (-Complex.I * x 1)
              = Complex.I * (lam * x 0) := by rw [e0]
            _ = Complex.I * lam * x 0 := by ring
        have hleft : Complex.I * (-Complex.I * x 1) = x 1 := by
          calc Complex.I * (-Complex.I * x 1)
              = -(Complex.I * Complex.I) * x 1 := by ring
            _ = x 1 := by rw [Complex.I_mul_I]; ring
        rw [← hleft]
        exact hmul
      have hx0_ne : x 0 ≠ 0 := by
        intro h0
        have hx1z : x 1 = 0 := by rw [hx1_eq, h0]; ring
        have hx2z : x 2 = 0 := by rw [hx2]; exact h0
        apply hx_ne
        funext i
        fin_cases i
        · exact h0
        · exact hx1z
        · exact hx2z
      have he1' : Complex.I * x 0 + Complex.I * lam * x 0 +
          Complex.I * x 0 = lam * (Complex.I * lam * x 0) := by
        have h := e1
        rw [hx1_eq, hx2] at h
        exact h
      have hpoly : Complex.I * (x 0 * (lam ^ 2 - lam - 2)) = 0 := by
        have h := he1'
        linear_combination -h
      have hfac : x 0 * (lam ^ 2 - lam - 2) = 0 := by
        rcases mul_eq_zero.mp hpoly with hI | h
        · exact absurd hI Complex.I_ne_zero
        · exact h
      have hzero : lam ^ 2 - lam - 2 = 0 :=
        (mul_eq_zero.mp hfac).resolve_left hx0_ne
      have hprod : (lam - 2) * (lam + 1) = 0 := by
        rw [show (lam - 2) * (lam + 1) = lam ^ 2 - lam - 2 by ring]
        exact hzero
      rcases mul_eq_zero.mp hprod with h2 | hneg
      · right; right
        have hlam : lam = 2 := sub_eq_zero.mp h2
        refine ⟨hlam, x 0, hx0_ne, ?_⟩
        funext i
        fin_cases i
        · simp [evec2]
        · simp [evec2, hx1_eq, hlam]
          ring
        · simp [evec2, hx2]
      · right; left
        have hlam : lam = -1 := by
          calc lam = -1 + (lam + 1) := by ring
            _ = -1 := by rw [hneg, add_zero]
        refine ⟨hlam, x 0, hx0_ne, ?_⟩
        funext i
        fin_cases i
        · simp [evecNeg1]
        · simp [evecNeg1, hx1_eq, hlam]
          ring
        · simp [evecNeg1, hx2]
  · intro hright
    rcases hright with h0 | hneg | h2
    · rcases h0 with ⟨rfl, c, hc, hx⟩
      rw [hx, Matrix.mulVec_smul, mulVec_evec0]
      simp
    · rcases hneg with ⟨rfl, c, hc, hx⟩
      rw [hx, Matrix.mulVec_smul, mulVec_evecNeg1]
      funext i
      simp [Pi.smul_apply, smul_eq_mul]
    · rcases h2 with ⟨rfl, c, hc, hx⟩
      rw [hx, Matrix.mulVec_smul, mulVec_evec2]
      funext i
      simp [Pi.smul_apply, smul_eq_mul]
      ring

theorem p5_b : p5_b_stmt := by
  unfold p5_b_stmt
  constructor
  · intro lam
    constructor
    · rintro ⟨x, hx_ne, hx⟩
      have h := (matA_eigen_iff lam x hx_ne).mp hx
      rcases h with h0 | hneg | h2
      · exact Or.inl h0.1
      · exact Or.inr (Or.inl hneg.1)
      · exact Or.inr (Or.inr h2.1)
    · rintro (rfl | rfl | rfl)
      · exact ⟨evec0, evec0_ne, by simpa using mulVec_evec0⟩
      · exact ⟨evecNeg1, evecNeg1_ne, mulVec_evecNeg1⟩
      · exact ⟨evec2, evec2_ne, mulVec_evec2⟩
  · intro lam x hx_ne
    exact matA_eigen_iff lam x hx_ne

/-! ### 5-c: unitary diagonalization -/

private lemma invSqrtC_mul_self (r : ℝ) (hr : 0 < r) :
    invSqrtC r * invSqrtC r = ((1 / r : ℝ) : ℂ) := by
  unfold invSqrtC
  rw [← Complex.ofReal_mul]
  congr 1
  have hne : Real.sqrt r ≠ 0 := Real.sqrt_ne_zero'.mpr hr
  field_simp [hne]
  rw [Real.sq_sqrt hr.le]

private lemma u2_sq : invSqrtC 2 * invSqrtC 2 = ((1 / 2 : ℝ) : ℂ) :=
  invSqrtC_mul_self 2 (by norm_num)

private lemma u3_sq : invSqrtC 3 * invSqrtC 3 = ((1 / 3 : ℝ) : ℂ) :=
  invSqrtC_mul_self 3 (by norm_num)

private lemma u6_sq : invSqrtC 6 * invSqrtC 6 = ((1 / 6 : ℝ) : ℂ) :=
  invSqrtC_mul_self 6 (by norm_num)

private lemma u2_sq_pow : (invSqrtC 2) ^ 2 = ((1 / 2 : ℝ) : ℂ) := by
  rw [sq]; exact u2_sq

private lemma u3_sq_pow : (invSqrtC 3) ^ 2 = ((1 / 3 : ℝ) : ℂ) := by
  rw [sq]; exact u3_sq

private lemma u6_sq_pow : (invSqrtC 6) ^ 2 = ((1 / 6 : ℝ) : ℂ) := by
  rw [sq]; exact u6_sq

private lemma star_invSqrtC (r : ℝ) : star (invSqrtC r) = invSqrtC r := by
  unfold invSqrtC
  rw [Complex.star_def]
  exact Complex.conj_ofReal _

private lemma conj_invSqrtC (r : ℝ) : starRingEnd ℂ (invSqrtC r) = invSqrtC r :=
  star_invSqrtC r

private lemma matU_conjTranspose_mul : matUᴴ * matU = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, matU, Matrix.mul_apply, Fin.sum_univ_three,
      conj_invSqrtC, u2_sq, u3_sq, u6_sq, Complex.conj_ofNat, Complex.conj_I] <;>
    ring_nf <;> norm_num [Complex.I_sq, u2_sq_pow, u3_sq_pow, u6_sq_pow]

private lemma matA_mul_matU : matA * matU = matU * diagEigen := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matA, matU, diagEigen, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem p5_c : p5_c_stmt := by
  unfold p5_c_stmt
  constructor
  · exact matU_conjTranspose_mul
  · calc
      matUᴴ * matA * matU = matUᴴ * (matA * matU) := by rw [Matrix.mul_assoc]
      _ = matUᴴ * (matU * diagEigen) := by rw [matA_mul_matU]
      _ = (matUᴴ * matU) * diagEigen := by rw [← Matrix.mul_assoc]
      _ = 1 * diagEigen := by rw [matU_conjTranspose_mul]
      _ = diagEigen := by rw [Matrix.one_mul]

theorem p5 : p5_stmt := ⟨p5_a, p5_b, p5_c⟩

end

end awesome_exams.ma103.final.y2023_fall.p5
