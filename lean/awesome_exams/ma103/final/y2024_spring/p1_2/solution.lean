module

public import awesome_exams.ma103.final.y2024_spring.p1_2.statement

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p1_2

open scoped Matrix

public section

private lemma pos_eig_comm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) (hμ : 0 < μ)
    (h : IsEigenvalue (A * Aᵀ) μ) : IsEigenvalue (Aᵀ * A) μ := by
  obtain ⟨v, hv, hmul⟩ := h
  refine ⟨Aᵀ *ᵥ v, ?_, ?_⟩
  · intro hz
    have h1 : μ • v = 0 := by
      calc μ • v = (A * Aᵀ) *ᵥ v := hmul.symm
        _ = A *ᵥ (Aᵀ *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = A *ᵥ 0 := by rw [hz]
        _ = 0 := Matrix.mulVec_zero A
    exact hv (funext fun i => by
      have hi := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hμ.ne')
  · calc (Aᵀ * A) *ᵥ (Aᵀ *ᵥ v)
        = Aᵀ *ᵥ ((A * Aᵀ) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Aᵀ *ᵥ (μ • v) := by rw [hmul]
      _ = μ • (Aᵀ *ᵥ v) := Matrix.mulVec_smul Aᵀ μ v

theorem p1_2 : p1_2_stmt := by
  refine ⟨?_, ?_⟩
  · let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    refine ⟨1, 1, Nat.one_pos, Nat.one_pos, A, 1, 0, 1, 0, ?_, ?_, by norm_num⟩
    · refine ⟨by simp, by simp, fun _ _ _ => rfl, fun _ _ _ => le_rfl, by simp [A]⟩
    · refine ⟨fun _ => 1, ?_, ?_⟩
      · intro h
        have h0 := congrFun h 0
        simp at h0
      · ext i
        simp [A]
  · intro m n A U S V ⟨hU, hV, hSdiag, _, hA⟩
    have hSST_diag : ∀ i k : Fin m, (S * Sᵀ) i k =
        if i = k then (∑ j : Fin n, S i j ^ 2) else 0 := by
      intro i k
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      by_cases hik : i = k
      · subst hik
        simp [sq]
      · simp only [ite_eq_right hik]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : i.val = j.val
        · have hkj : k.val ≠ j.val := fun h => hik (Fin.ext (hij.trans h.symm))
          rw [hSdiag k j hkj, mul_zero]
        · rw [hSdiag i j hij, zero_mul]
    have hSTS_diag : ∀ j l : Fin n, (Sᵀ * S) j l =
        if j = l then (∑ i : Fin m, S i j ^ 2) else 0 := by
      intro j l
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      by_cases hjl : j = l
      · subst hjl
        simp [sq]
      · simp only [ite_eq_right hjl]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hij : i.val = j.val
        · have hil : i.val ≠ l.val := fun h => hjl (Fin.ext (hij.symm.trans h))
          rw [hSdiag i l hil, mul_zero]
        · rw [hSdiag i j hij, zero_mul]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine ⟨∑ j : Fin n, S i j ^ 2, ?_⟩
      have hAAT : A * Aᵀ = U * (S * Sᵀ) * Uᵀ := by
        rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        calc (U * S * Vᵀ) * (V * (Sᵀ * Uᵀ))
            = U * S * (Vᵀ * V) * Sᵀ * Uᵀ := by simp only [Matrix.mul_assoc]
          _ = U * (S * Sᵀ) * Uᵀ := by rw [hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      have hmat : (A * Aᵀ) * U = U * (S * Sᵀ) := by
        rw [hAAT]
        calc U * (S * Sᵀ) * Uᵀ * U = U * (S * Sᵀ) * (Uᵀ * U) := by
              rw [Matrix.mul_assoc (U * (S * Sᵀ))]
          _ = U * (S * Sᵀ) := by rw [hU, Matrix.mul_one]
      ext k
      have hki := congrFun (congrFun hmat k) i
      have hlhs : ((A * Aᵀ) *ᵥ U.col i) k = ((A * Aᵀ) * U) k i := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col]
      have hrhs : ((U * (S * Sᵀ)) k i) = (∑ j : Fin n, S i j ^ 2) * U k i := by
        simp only [Matrix.mul_apply, hSST_diag]
        simp [mul_comm]
      rw [hlhs, hki, hrhs]
      simp [Matrix.col, Pi.smul_apply, smul_eq_mul]
    · intro j
      refine ⟨∑ i : Fin m, S i j ^ 2, ?_⟩
      have hATA : Aᵀ * A = V * (Sᵀ * S) * Vᵀ := by
        rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        calc (V * (Sᵀ * Uᵀ)) * (U * S * Vᵀ)
            = V * Sᵀ * (Uᵀ * U) * S * Vᵀ := by simp only [Matrix.mul_assoc]
          _ = V * (Sᵀ * S) * Vᵀ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      have hmat : (Aᵀ * A) * V = V * (Sᵀ * S) := by
        rw [hATA]
        calc V * (Sᵀ * S) * Vᵀ * V = V * (Sᵀ * S) * (Vᵀ * V) := by
              rw [Matrix.mul_assoc (V * (Sᵀ * S))]
          _ = V * (Sᵀ * S) := by rw [hV, Matrix.mul_one]
      ext l
      have hlj := congrFun (congrFun hmat l) j
      have hlhs : ((Aᵀ * A) *ᵥ V.col j) l = ((Aᵀ * A) * V) l j := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col]
      have hrhs : ((V * (Sᵀ * S)) l j) = (∑ i : Fin m, S i j ^ 2) * V l j := by
        simp only [Matrix.mul_apply, hSTS_diag]
        simp [mul_comm]
      rw [hlhs, hlj, hrhs]
      simp [Matrix.col, Pi.smul_apply, smul_eq_mul]
    · intro μ hμ
      exact ⟨pos_eig_comm A μ hμ, by
        intro h
        have := pos_eig_comm Aᵀ μ hμ (by simpa [Matrix.transpose_transpose] using h)
        simpa [Matrix.transpose_transpose] using this⟩

end

end awesome_exams.ma103.final.y2024_spring.p1_2
