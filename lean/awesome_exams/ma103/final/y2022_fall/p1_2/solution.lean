module

public import awesome_exams.ma103.final.y2022_fall.p1_2.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p1_2

open scoped Matrix

public section

private lemma row_sum {P : Matrix (Fin 5) (Fin 5) ℝ} (hP : IsPermutationMatrix P) (i : Fin 5) :
    ∑ j : Fin 5, P i j = 1 := by
  obtain ⟨j0, hj0, huniq⟩ := hP.2.1 i
  rw [Finset.sum_eq_single_of_mem j0 (Finset.mem_univ j0)]
  · exact hj0
  · intro j _ hne
    rcases hP.1 i j with h | h
    · exact h
    · exact absurd (huniq j h) hne

private lemma col_sum {P : Matrix (Fin 5) (Fin 5) ℝ} (hP : IsPermutationMatrix P) (j : Fin 5) :
    ∑ i : Fin 5, P i j = 1 := by
  obtain ⟨i0, hi0, huniq⟩ := hP.2.2 j
  rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ i0)]
  · exact hi0
  · intro i _ hne
    rcases hP.1 i j with h | h
    · exact h
    · exact absurd (huniq i h) hne

private lemma perm_orth {P : Matrix (Fin 5) (Fin 5) ℝ} (hP : IsPermutationMatrix P) :
    Pᵀ * P = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  obtain ⟨k0, hk0, huniq⟩ := hP.2.2 j
  rw [Finset.sum_eq_single_of_mem k0 (Finset.mem_univ k0)]
  · simp only [hk0, mul_one]
    by_cases hij : i = j
    · subst hij
      simp [hk0]
    · have hzero : P k0 i = 0 := by
        rcases hP.1 k0 i with h | h
        · exact h
        · exfalso
          obtain ⟨j1, hj1, hju⟩ := hP.2.1 k0
          exact hij ((hju i h).trans (hju j hk0).symm)
      simp [hij, hzero]
  · intro k _ hkne
    have hkj : P k j = 0 := by
      rcases hP.1 k j with h | h
      · exact h
      · exact absurd (huniq k h) hkne
    simp [hkj]

private lemma perm_eigen {P : Matrix (Fin 5) (Fin 5) ℝ} (hP : IsPermutationMatrix P) :
    ∃ (lam : ℝ) (v : Fin 5 → ℝ), v ≠ 0 ∧ P *ᵥ v = lam • v := by
  refine ⟨1, fun _ => (1 : ℝ), ?_, ?_⟩
  · intro h
    have := congrFun h 0
    norm_num at this
  · ext i
    have h := row_sum hP i
    simpa [Matrix.mulVec, dotProduct] using h

private def cycF : Fin 5 → Fin 5 := fun i =>
  if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 0 else i

private noncomputable def cycPerm : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective cycF (by decide)

private noncomputable def P3cycle : Matrix (Fin 5) (Fin 5) ℝ :=
  Equiv.Perm.permMatrix ℝ cycPerm

private lemma permMatrix_apply (σ : Equiv.Perm (Fin 5)) (i j : Fin 5) :
    Equiv.Perm.permMatrix ℝ σ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma P3cycle_apply (i j : Fin 5) :
    P3cycle i j = if cycPerm i = j then 1 else 0 := by
  unfold P3cycle
  exact permMatrix_apply cycPerm i j

private lemma cycPerm_pow3 : cycPerm ^ 3 = 1 := by
  ext i
  fin_cases i <;> simp [pow_succ, Equiv.Perm.mul_apply, cycPerm,
    Equiv.ofBijective_apply, cycF]

private lemma P3cycle_perm : IsPermutationMatrix P3cycle := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [P3cycle_apply]
    split_ifs <;> simp
  · intro i
    refine ⟨cycPerm i, ?_, ?_⟩
    · change P3cycle i (cycPerm i) = 1
      rw [P3cycle_apply]
      simp
    · intro j hj
      rw [P3cycle_apply] at hj
      split_ifs at hj with h
      · exact h.symm
      · norm_num at hj
  · intro j
    refine ⟨cycPerm.symm j, ?_, ?_⟩
    · change P3cycle (cycPerm.symm j) j = 1
      rw [P3cycle_apply]
      rw [Equiv.apply_symm_apply]
      simp
    · intro i hi
      rw [P3cycle_apply] at hi
      split_ifs at hi with h
      · have h' := congrArg cycPerm.symm h
        simpa using h'
      · norm_num at hi

private lemma P3cycle_pow3 : P3cycle ^ 3 = 1 := by
  let φ : Equiv.Perm (Fin 5) →* Matrix (Fin 5) (Fin 5) ℝ := Matrix.permMatrixHom
  have hφ : P3cycle = φ cycPerm.symm := by
    unfold P3cycle
    rw [Matrix.permMatrixHom_apply]
    change Equiv.Perm.permMatrix ℝ cycPerm = Equiv.Perm.permMatrix ℝ cycPerm.symm⁻¹
    rw [Equiv.Perm.inv_def, Equiv.symm_symm]
  have hsymm3 : cycPerm.symm ^ 3 = 1 := by
    rw [show cycPerm.symm = cycPerm⁻¹ from (Equiv.Perm.inv_def cycPerm).symm]
    rw [inv_pow, cycPerm_pow3, inv_one]
  calc P3cycle ^ 3 = (φ cycPerm.symm) ^ 3 := by rw [hφ]
    _ = φ (cycPerm.symm ^ 3) := by rw [map_pow]
    _ = φ 1 := by rw [hsymm3]
    _ = 1 := map_one φ

private lemma P3cycle_ne_one : P3cycle ≠ 1 := by
  intro h
  have h00 : P3cycle 0 0 = (0 : ℝ) := by
    unfold P3cycle
    rw [permMatrix_apply]
    have hσ : cycPerm 0 = (1 : Fin 5) := by
      simp [cycPerm, Equiv.ofBijective_apply, cycF]
    rw [hσ]
    norm_num
  rw [h] at h00
  simp at h00

theorem p1_2 : p1_2_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hP
    exact perm_orth hP
  · intro P hP
    exact perm_eigen hP
  · refine ⟨P3cycle, P3cycle_perm, ?_⟩
    intro hdiag
    unfold IsDiagonalizableOverR at hdiag
    obtain ⟨Q, d, hQdet, hPQ⟩ := hdiag
    have hQunitDet : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet
    let D : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal d
    have hP3 : P3cycle ^ 3 = 1 := P3cycle_pow3
    have hPQ2 : P3cycle ^ 2 * Q = Q * D ^ 2 := by
      calc P3cycle ^ 2 * Q = (P3cycle * P3cycle) * Q := by rw [pow_two]
        _ = P3cycle * (P3cycle * Q) := by rw [Matrix.mul_assoc]
        _ = P3cycle * (Q * D) := by rw [hPQ]
        _ = (P3cycle * Q) * D := by rw [← Matrix.mul_assoc]
        _ = (Q * D) * D := by rw [hPQ]
        _ = Q * (D * D) := by rw [Matrix.mul_assoc]
        _ = Q * D ^ 2 := by rw [pow_two]
    have hPQ3 : P3cycle ^ 3 * Q = Q * D ^ 3 := by
      calc P3cycle ^ 3 * Q = (P3cycle ^ 2 * P3cycle) * Q := by
            rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ]
        _ = P3cycle ^ 2 * (P3cycle * Q) := by rw [Matrix.mul_assoc]
        _ = P3cycle ^ 2 * (Q * D) := by rw [hPQ]
        _ = (P3cycle ^ 2 * Q) * D := by rw [← Matrix.mul_assoc]
        _ = (Q * D ^ 2) * D := by rw [hPQ2]
        _ = Q * (D ^ 2 * D) := by rw [Matrix.mul_assoc]
        _ = Q * D ^ 3 := by
            have hp : D ^ 2 * D = D ^ 3 := by noncomm_ring
            rw [hp]
    have hQD3 : Q = Q * D ^ 3 := by
      have h := hPQ3
      rw [hP3, Matrix.one_mul] at h
      exact h
    have hinv_mul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQunitDet
    have hD3 : D ^ 3 = 1 := by
      calc D ^ 3 = 1 * D ^ 3 := by rw [Matrix.one_mul]
        _ = (Q⁻¹ * Q) * D ^ 3 := by rw [hinv_mul]
        _ = Q⁻¹ * (Q * D ^ 3) := by rw [Matrix.mul_assoc]
        _ = Q⁻¹ * Q := by rw [← hQD3]
        _ = 1 := hinv_mul
    have hD3diag : Matrix.diagonal (fun i => d i ^ 3) = 1 := by
      rw [← hD3]
      change Matrix.diagonal (d ^ 3) = Matrix.diagonal d ^ 3
      exact (Matrix.diagonal_pow d 3).symm
    have hd_cube : ∀ i : Fin 5, d i ^ 3 = 1 := by
      intro i
      have h := congrFun (congrFun hD3diag i) i
      simpa [Matrix.diagonal_apply, Matrix.one_apply] using h
    have hd_one : ∀ i : Fin 5, d i = 1 := by
      intro i
      have hci := hd_cube i
      have hfac : (d i - 1) * (d i ^ 2 + d i + 1) = 0 := by
        calc (d i - 1) * (d i ^ 2 + d i + 1) = d i ^ 3 - 1 := by ring
          _ = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · nlinarith [sq_nonneg (d i + 1 / 2)]
    have hD1 : D = 1 := by
      change Matrix.diagonal d = 1
      have hd : d = fun _ => (1 : ℝ) := by
        funext i
        exact hd_one i
      rw [hd]
      simp [Matrix.diagonal_one]
    have hP1 : P3cycle = 1 := by
      have hmul_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQunitDet
      calc P3cycle = P3cycle * 1 := by rw [Matrix.mul_one]
        _ = P3cycle * (Q * Q⁻¹) := by rw [hmul_inv]
        _ = (P3cycle * Q) * Q⁻¹ := by rw [Matrix.mul_assoc]
        _ = (Q * D) * Q⁻¹ := by rw [hPQ]
        _ = (Q * 1) * Q⁻¹ := by rw [hD1]
        _ = Q * Q⁻¹ := by rw [Matrix.mul_one]
        _ = 1 := hmul_inv
    exact P3cycle_ne_one hP1
  · intro P hP v hv
    have horth : Pᵀ * P = 1 := perm_orth hP
    have h : (Pᵀ * P) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rw [horth, Matrix.one_mulVec] at h
    exact h

end

end awesome_exams.ma103.final.y2022_fall.p1_2
