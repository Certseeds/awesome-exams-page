module

public import awesome_exams.ma103.final.y2023_fall.p2_2.statement
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2023_fall.p2_2

open scoped Matrix

public section

private lemma matAtA_eq : matAᵀ * matA = !![6, -1; -1, 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matA, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma mulVec_M_zero (v : Fin 2 → ℝ) :
    (Matrix.mulVec (matAᵀ * matA) v) 0 = 6 * v 0 - v 1 := by
  rw [matAtA_eq]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private lemma mulVec_M_one (v : Fin 2 → ℝ) :
    (Matrix.mulVec (matAᵀ * matA) v) 1 = -v 0 + 6 * v 1 := by
  rw [matAtA_eq]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma isSingularValue_sqrt5 : IsSingularValue matA (Real.sqrt 5) := by
  refine ⟨Real.sqrt_nonneg 5, ![1, 1], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    funext i
    fin_cases i
    · change ((matAᵀ * matA) *ᵥ ![1, 1]) 0 =
        (Real.sqrt 5 ^ 2 • ![1, 1]) 0
      rw [mulVec_M_zero, hsq]
      norm_num
    · change ((matAᵀ * matA) *ᵥ ![1, 1]) 1 =
        (Real.sqrt 5 ^ 2 • ![1, 1]) 1
      rw [mulVec_M_one, hsq]
      norm_num

private lemma isSingularValue_sqrt7 : IsSingularValue matA (Real.sqrt 7) := by
  refine ⟨Real.sqrt_nonneg 7, ![1, -1], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · have hsq : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    funext i
    fin_cases i
    · change ((matAᵀ * matA) *ᵥ ![1, -1]) 0 =
        (Real.sqrt 7 ^ 2 • ![1, -1]) 0
      rw [mulVec_M_zero, hsq]
      norm_num
    · change ((matAᵀ * matA) *ᵥ ![1, -1]) 1 =
        (Real.sqrt 7 ^ 2 • ![1, -1]) 1
      rw [mulVec_M_one, hsq]
      norm_num

theorem p2_2 : p2_2_stmt := by
  intro s
  constructor
  · intro hs
    rcases hs with ⟨hs_nonneg, v, hv_ne, hv⟩
    have h0 : 6 * v 0 - v 1 = s ^ 2 * v 0 := by
      have := congrFun hv 0
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [mulVec_M_zero] at this
      exact this
    have h1 : -v 0 + 6 * v 1 = s ^ 2 * v 1 := by
      have := congrFun hv 1
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [mulVec_M_one] at this
      exact this
    have hv0_ne : v 0 ≠ 0 := by
      intro hv0
      have hv1 : v 1 = 0 := by
        have := h0
        rw [hv0] at this
        linarith
      apply hv_ne
      funext i
      fin_cases i
      · exact hv0
      · exact hv1
    have hv1_eq : v 1 = (6 - s ^ 2) * v 0 := by
      linarith
    have hrel : v 0 * ((s ^ 2 - 5) * (s ^ 2 - 7)) = 0 := by
      have h := h1
      rw [hv1_eq] at h
      have hzero : -v 0 + 6 * ((6 - s ^ 2) * v 0) -
          s ^ 2 * ((6 - s ^ 2) * v 0) = 0 := by linarith
      have hfac : -v 0 + 6 * ((6 - s ^ 2) * v 0) -
          s ^ 2 * ((6 - s ^ 2) * v 0) =
          v 0 * ((s ^ 2 - 5) * (s ^ 2 - 7)) := by ring
      rw [hfac] at hzero
      exact hzero
    rcases mul_eq_zero.mp hrel with hzero | hprod
    · exact absurd hzero hv0_ne
    · rcases mul_eq_zero.mp hprod with h5 | h7
      · left
        have hsq : s ^ 2 = 5 := by linarith
        have h := Real.sqrt_sq hs_nonneg
        rw [hsq] at h
        exact h.symm
      · right
        have hsq : s ^ 2 = 7 := by linarith
        have h := Real.sqrt_sq hs_nonneg
        rw [hsq] at h
        exact h.symm
  · rintro (rfl | rfl)
    · exact isSingularValue_sqrt5
    · exact isSingularValue_sqrt7

end

end awesome_exams.ma103.final.y2023_fall.p2_2
