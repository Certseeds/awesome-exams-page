module

public import awesome_exams.ma103.final.y2022_fall.p6.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p6

open scoped Matrix

public section

private lemma dotProduct_self_eq_sum_sq {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ v = ∑ i : Fin n, (v i) ^ 2 := by
  simp [dotProduct, pow_two]

private lemma vecNorm_mulVec_orth {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonal Q) (v : Fin n → ℝ) :
    vecNorm (Q *ᵥ v) = vecNorm v := by
  have hQ' : Qᵀ * Q = 1 := hQ
  have hdot : dotProduct (Q *ᵥ v) (Q *ᵥ v) = dotProduct v v := by
    rw [Matrix.dotProduct_mulVec]
    rw [← Matrix.mulVec_transpose]
    rw [Matrix.mulVec_mulVec, hQ', Matrix.one_mulVec]
  rw [dotProduct_self_eq_sum_sq] at hdot
  rw [dotProduct_self_eq_sum_sq] at hdot
  simp only [vecNorm]
  rw [hdot]

private lemma augFamily_zero (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ)
    (α : Fin (n - 1) → (Fin n → ℝ)) :
    augFamily n hn x α ⟨0, hn⟩ = x := by
  unfold augFamily
  have hcast : Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt hn)).symm (⟨0, hn⟩ : Fin n) =
      (0 : Fin (n - 1 + 1)) := by
    ext
    simp
  rw [hcast, Fin.cons_zero]

theorem p6_a : p6_a_stmt := by
  intro n x y hx hy h
  obtain ⟨S, hS, hSx⟩ := h
  have hnorm := vecNorm_mulVec_orth hS x
  rw [hSx] at hnorm
  exact hnorm.symm

theorem p6_b : p6_b_stmt := by
  intro n x hx
  have hsurj : Function.Surjective (Matrix.mulVecLin (rowMat x)) := by
    intro y
    obtain ⟨j, hj⟩ : ∃ j : Fin n, x j ≠ 0 := by
      by_contra h
      apply hx
      funext j
      by_contra hj
      exact h ⟨j, hj⟩
    refine ⟨Pi.single j (y 0 / x j), ?_⟩
    ext i
    fin_cases i
    have hmul : (rowMat x *ᵥ Pi.single j (y 0 / x j)) 0 = y 0 := by
      simp only [rowMat, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp
        field_simp [hj]
      · intro k _ hk
        simp [hk]
    simpa [Matrix.mulVecLin_apply] using hmul
  have hrank : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (rowMat x))) = 1 := by
    rw [LinearMap.range_eq_top_of_surjective _ hsurj]
    simp
  have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (rowMat x))
  have hdom : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  rw [hrank, hdom] at hnull
  change Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (rowMat x))) = n - 1
  omega

theorem p6_c : p6_c_stmt := by
  intro n hn x hx α hbasis
  obtain ⟨hmem, hlin, hspan⟩ := hbasis
  have hxnot : x ∉ nullSpace x := by
    intro hxmem
    have hker : Matrix.mulVecLin (rowMat x) x = 0 := hxmem
    have hdot : x ⬝ᵥ x = 0 := by
      have h := congrFun hker 0
      simpa [rowMat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h
    exact hx (dotProduct_self_eq_zero.mp hdot)
  have hxnotspan : x ∉ Submodule.span ℝ (Set.range α) := by
    intro hs
    apply hxnot
    rw [← hspan]
    exact hs
  have hcons : LinearIndependent ℝ (Fin.cons x α : Fin (n - 1 + 1) → (Fin n → ℝ)) :=
    hlin.finCons hxnotspan
  have hcast_eq : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt hn)
  have hcomp := hcons.comp (Fin.cast hcast_eq.symm) (Fin.cast_injective _)
  unfold augFamily
  exact hcomp

theorem p6_d : p6_d_stmt := by
  intro n hn x hx α hbasis Q R hQorth hRtri hQR
  obtain ⟨hmem, hlin, hspan⟩ := hbasis
  let rcol : Fin n → ℝ := fun i => R i ⟨0, hn⟩
  have hcol : x = Q *ᵥ rcol := by
    ext i
    have h := congrFun (congrFun hQR i) ⟨0, hn⟩
    have hx0 := augFamily_zero n hn x α
    simpa [colMatrix, rcol, hx0, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  have hnorm := vecNorm_mulVec_orth hQorth rcol
  rw [← hcol] at hnorm
  have hrcol : rcol = Pi.single ⟨0, hn⟩ (R ⟨0, hn⟩ ⟨0, hn⟩) := by
    funext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      simp [rcol]
    · have hval : (0 : ℕ) < (i : ℕ) := by
        have hne0 : (i : ℕ) ≠ 0 := by
          intro h0
          apply hi
          ext
          simpa using h0
        omega
      have hzero : R i ⟨0, hn⟩ = 0 := hRtri i ⟨0, hn⟩ hval
      simp [rcol, hzero, hi]
  have hnorm_single : vecNorm (Pi.single ⟨0, hn⟩ (R ⟨0, hn⟩ ⟨0, hn⟩)) =
      |R ⟨0, hn⟩ ⟨0, hn⟩| := by
    simp only [vecNorm]
    have hsum : (∑ i : Fin n, (Pi.single ⟨0, hn⟩ (R ⟨0, hn⟩ ⟨0, hn⟩) i) ^ 2) =
        (R ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 := by
      rw [Finset.sum_eq_single_of_mem ⟨0, hn⟩ (Finset.mem_univ _)]
      · simp
      · intro i _ hi
        simp [hi]
    rw [hsum, Real.sqrt_sq_eq_abs]
  rw [hrcol] at hnorm
  rw [hnorm_single] at hnorm
  exact hnorm.symm


private lemma reflection_orth {n : ℕ} (v : Fin n → ℝ) (hd : v ⬝ᵥ v ≠ 0) :
    IsOrthogonal (1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v) := by
  let d : ℝ := v ⬝ᵥ v
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec v v
  let c : ℝ := 2 / d
  have hA : Aᵀ = A := by simp [A]
  have hAA : A * A = d • A := by
    change Matrix.vecMulVec v v * Matrix.vecMulVec v v = d • Matrix.vecMulVec v v
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  have hd' : d ≠ 0 := by simpa [d] using hd
  have hc : c ^ 2 * d = c + c := by
    simp only [c]
    field_simp [hd']
    ring
  have hST : (1 - c • A)ᵀ = 1 - c • A := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hA]
  change (1 - c • A)ᵀ * (1 - c • A) = 1
  rw [hST]
  have hBB : (c • A) * (c • A) = c ^ 2 • (A * A) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  calc (1 - c • A) * (1 - c • A)
      = 1 * (1 - c • A) - (c • A) * (1 - c • A) := by rw [Matrix.sub_mul]
    _ = (1 - c • A) - ((c • A) * 1 - (c • A) * (c • A)) := by
          rw [Matrix.one_mul, Matrix.mul_sub]
    _ = (1 - c • A) - ((c • A) - (c • A) * (c • A)) := by rw [Matrix.mul_one]
    _ = 1 - c • A - c • A + (c • A) * (c • A) := by abel
    _ = 1 - c • A - c • A + c ^ 2 • (d • A) := by rw [hBB, hAA]
    _ = 1 - c • A - c • A + (c ^ 2 * d) • A := by rw [smul_smul]
    _ = 1 - c • A - c • A + (c + c) • A := by rw [hc]
    _ = 1 := by
          rw [add_smul]
          abel

private lemma reflection_mulVec {n : ℕ} (v x : Fin n → ℝ) :
    (1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v) *ᵥ x =
      x - (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) • v := by
  let d : ℝ := v ⬝ᵥ v
  let c : ℝ := 2 / d
  calc (1 - c • Matrix.vecMulVec v v) *ᵥ x
      = 1 *ᵥ x - (c • Matrix.vecMulVec v v) *ᵥ x := by rw [Matrix.sub_mulVec]
    _ = x - c • (Matrix.vecMulVec v v *ᵥ x) := by
          rw [Matrix.one_mulVec, Matrix.smul_mulVec]
    _ = x - c • ((v ⬝ᵥ x) • v) := by
          rw [Matrix.vecMulVec_mulVec]
          simp
    _ = x - (c * (v ⬝ᵥ x)) • v := by rw [smul_smul]
    _ = x - (2 * (v ⬝ᵥ x) / d) • v := by
          simp only [c]
          ring_nf

theorem p6_e : p6_e_stmt := by
  intro n x y hx hy hnorm
  by_cases hxy : x = y
  · subst hxy
    refine ⟨1, ?_, ?_⟩
    · change (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1 = 1
      simp
    · simp [Matrix.one_mulVec]
  · let v : Fin n → ℝ := x - y
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hxy
      funext i
      have h := congrFun hv0 i
      exact sub_eq_zero.mp h
    have hd : v ⬝ᵥ v ≠ 0 := by
      intro h0
      exact hv_ne (dotProduct_self_eq_zero.mp h0)
    have hsq_eq : ∑ i : Fin n, (x i) ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
      have h := congrArg (fun t : ℝ => t ^ 2) hnorm
      simp only [vecNorm] at h
      have hxnn : 0 ≤ ∑ i : Fin n, (x i) ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
      have hynn : 0 ≤ ∑ i : Fin n, (y i) ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg (y i))
      rwa [Real.sq_sqrt hxnn, Real.sq_sqrt hynn] at h
    have hdotxx : x ⬝ᵥ x = y ⬝ᵥ y := by
      rw [dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq]
      exact hsq_eq
    have hVX : v ⬝ᵥ x = x ⬝ᵥ x - y ⬝ᵥ x := by
      change (x - y) ⬝ᵥ x = x ⬝ᵥ x - y ⬝ᵥ x
      rw [sub_dotProduct]
    have hVV : v ⬝ᵥ v = 2 * (v ⬝ᵥ x) := by
      change (x - y) ⬝ᵥ (x - y) = 2 * ((x - y) ⬝ᵥ x)
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, sub_dotProduct]
      rw [dotProduct_comm y x]
      nlinarith [hdotxx]
    have hcoef : 2 * (v ⬝ᵥ x) / (v ⬝ᵥ v) = 1 := by
      rw [hVV]
      have hd2 : 2 * (v ⬝ᵥ x) ≠ 0 := by
        rw [← hVV]
        exact hd
      exact div_self hd2
    refine ⟨1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v, reflection_orth v hd, ?_⟩
    rw [reflection_mulVec v x, hcoef]
    have hxvy : x - v = y := by
      change x - (x - y) = y
      abel
    simpa using hxvy

theorem p6 : p6_stmt := ⟨p6_a, p6_b, p6_c, p6_d, p6_e⟩

end

end awesome_exams.ma103.final.y2022_fall.p6
