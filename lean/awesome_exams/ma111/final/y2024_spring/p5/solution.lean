module

public import awesome_exams.ma111.final.y2024_spring.p5.statement

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.final.y2024_spring.p5

open scoped Matrix

public section

/-! ### 5-2 的辅助引理与证明 -/

/-- 若 `∑ i, star (x i) * x i = 0`，则 `x = 0`（`ℂ` 上 Hermite 内积正定）。 -/
private lemma eq_zero_of_sum_star_mul_self {n : ℕ} {x : Fin n → ℂ}
    (h : ∑ i, star (x i) * x i = 0) : x = 0 := by
  have hnorm : ∑ i, Complex.normSq (x i) = 0 := by
    have h1 : (∑ i, star (x i) * x i) = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, show star (x i) = (starRingEnd ℂ) (x i) from rfl, Complex.mul_conj]
    have h2 : (((∑ i, Complex.normSq (x i) : ℝ) : ℂ)) = 0 := by
      rw [← h1, h]
    exact_mod_cast h2
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), Complex.normSq (x i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (x i))).mp hnorm
  funext i
  exact Complex.normSq_eq_zero.mp (hzero i (Finset.mem_univ i))

/-- `star x ⬝ᵥ x = 0` 蕴含 `x = 0`。 -/
private lemma eq_zero_of_star_dotProduct_self {n : ℕ} {x : Fin n → ℂ}
    (h : star x ⬝ᵥ x = 0) : x = 0 := by
  apply eq_zero_of_sum_star_mul_self
  simpa [dotProduct] using h

/-- 伴随恒等式：`star (Mᴴ *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (M *ᵥ y)`。 -/
private lemma star_conjTranspose_mulVec_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → ℂ) : star (Mᴴ *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  exact (Matrix.dotProduct_mulVec (star x) M y).symm

/-- 正规矩阵的特征向量也是 `Aᴴ` 的特征向量，特征值为原特征值的共轭。 -/
private lemma conjTranspose_mulVec_eq_of_normal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsNormal A) {lam : ℂ} {v : Fin n → ℂ} (hv : A *ᵥ v = lam • v) :
    Aᴴ *ᵥ v = star lam • v := by
  let T : Matrix (Fin n) (Fin n) ℂ := A - lam • 1
  have hTv : T *ᵥ v = 0 := by
    simp [T, Matrix.sub_mulVec, Matrix.smul_mulVec, hv]
  have hTd : Tᴴ = Aᴴ - star lam • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp [T, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
  have hTnormal : Tᴴ * T = T * Tᴴ := by
    simp only [T, hTd]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    rw [hA]
    simp only [smul_sub, smul_smul]
    rw [show star lam * lam = lam * star lam by ring]
    abel
  have hTv' : Tᴴ *ᵥ v = 0 := by
    apply eq_zero_of_star_dotProduct_self
    calc
      star (Tᴴ *ᵥ v) ⬝ᵥ (Tᴴ *ᵥ v)
          = star v ⬝ᵥ (T *ᵥ (Tᴴ *ᵥ v)) :=
              star_conjTranspose_mulVec_dotProduct T v (Tᴴ *ᵥ v)
      _ = star v ⬝ᵥ ((T * Tᴴ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ ((Tᴴ * T) *ᵥ v) := by rw [hTnormal]
      _ = star v ⬝ᵥ (Tᴴ *ᵥ (T *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hTv]; simp
  have hTv'' : Aᴴ *ᵥ v - star lam • v = 0 := by
    have : Tᴴ *ᵥ v = (Aᴴ *ᵥ v) - star lam • v := by
      rw [hTd]
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [← this]
    exact hTv'
  exact sub_eq_zero.mp hTv''

theorem p5_2 : p5_2_stmt := by
  intro n A hA lam mu hne v w hv hw
  have hAdj : Aᴴ *ᵥ v = star lam • v := conjTranspose_mulVec_eq_of_normal hA hv
  have hkey : star (Aᴴ *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (A *ᵥ w) :=
    star_conjTranspose_mulVec_dotProduct A v w
  have h1 : star v ⬝ᵥ (A *ᵥ w) = mu * (star v ⬝ᵥ w) := by
    rw [hw, dotProduct_smul, smul_eq_mul]
  have h2 : star (Aᴴ *ᵥ v) ⬝ᵥ w = lam * (star v ⬝ᵥ w) := by
    rw [hAdj, star_smul, star_star, smul_dotProduct, smul_eq_mul]
  have h3 : mu * (star v ⬝ᵥ w) = lam * (star v ⬝ᵥ w) := by
    rw [← h1, ← hkey, h2]
  have h4 : (mu - lam) * (star v ⬝ᵥ w) = 0 := by
    rw [sub_mul, h3, sub_self]
  have h5 : mu - lam ≠ 0 := sub_ne_zero.mpr hne.symm
  exact (mul_eq_zero.mp h4).resolve_left h5

/-! ### 5-3 的辅助引理 -/

/-- 酉共轭把正规矩阵映为正规矩阵。 -/
private lemma isNormal_conj_of_isNormal {n : ℕ} {U A : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnitary U) (hA : IsNormal A) : IsNormal (Uᴴ * A * U) := by
  rw [IsNormal] at hA ⊢
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hAdj : (Uᴴ * A * U)ᴴ = Uᴴ * Aᴴ * U := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hAdj]
  rw [show (Uᴴ * A * U) * (Uᴴ * Aᴴ * U) = Uᴴ * A * Aᴴ * U by
    rw [show (Uᴴ * A * U) * (Uᴴ * Aᴴ * U) = Uᴴ * A * (U * Uᴴ) * Aᴴ * U by noncomm_ring,
      hUU, Matrix.mul_one]]
  rw [show (Uᴴ * Aᴴ * U) * (Uᴴ * A * U) = Uᴴ * Aᴴ * A * U by
    rw [show (Uᴴ * Aᴴ * U) * (Uᴴ * A * U) = Uᴴ * Aᴴ * (U * Uᴴ) * A * U by noncomm_ring,
      hUU, Matrix.mul_one]]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᴴ A U, hA, Matrix.mul_assoc A Aᴴ U]

/-- 对角矩阵是正规矩阵。 -/
private lemma isNormal_diagonal {n : ℕ} (d : Fin n → ℂ) : IsNormal (Matrix.diagonal d) := by
  rw [IsNormal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-- 若 `∑ i, x i * star (x i) = 0`，则 `x = 0`。 -/
private lemma eq_zero_of_sum_mul_star {n : ℕ} {x : Fin n → ℂ}
    (h : ∑ i, x i * star (x i) = 0) : x = 0 := by
  have h' : star x = 0 := by
    apply eq_zero_of_sum_star_mul_self
    simpa [mul_comm] using h
  simpa using congrArg star h'

/-- 正规上三角矩阵的非对角元全为零。 -/
private lemma normal_upperTriangular_offdiag {n : ℕ} :
    ∀ (T : Matrix (Fin n) (Fin n) ℂ), IsUpperTriangular T → IsNormal T →
      ∀ i j : Fin n, i ≠ j → T i j = 0 := by
  induction n with
  | zero =>
      intro T _ _ i
      exact Fin.elim0 i
  | succ n ih =>
      intro T hU hN i j hij
      -- 第一步：第一行非对角元为零
      have h00 : (Tᴴ * T) 0 0 = (T * Tᴴ) 0 0 := by rw [hN]
      have hL : (Tᴴ * T) 0 0 = star (T 0 0) * T 0 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Matrix.conjTranspose_apply]
        have hz : ∀ k : Fin n, T k.succ 0 = 0 := fun k => hU k.succ 0 (by simp)
        simp [hz]
      have hR : (T * Tᴴ) 0 0 =
          T 0 0 * star (T 0 0) + ∑ k : Fin n, T 0 k.succ * star (T 0 k.succ) := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Matrix.conjTranspose_apply]
      have hsum : ∑ k : Fin n, T 0 k.succ * star (T 0 k.succ) = 0 := by
        have hLR : star (T 0 0) * T 0 0 =
            T 0 0 * star (T 0 0) + ∑ k : Fin n, T 0 k.succ * star (T 0 k.succ) := by
          calc star (T 0 0) * T 0 0 = (Tᴴ * T) 0 0 := hL.symm
            _ = (T * Tᴴ) 0 0 := h00
            _ = T 0 0 * star (T 0 0) +
                ∑ k : Fin n, T 0 k.succ * star (T 0 k.succ) := hR
        rw [mul_comm (star (T 0 0)) (T 0 0)] at hLR
        have hcancel : T 0 0 * star (T 0 0) + 0 =
            T 0 0 * star (T 0 0) + ∑ k : Fin n, T 0 k.succ * star (T 0 k.succ) := by
          rw [add_zero]; exact hLR
        exact (add_left_cancel hcancel).symm
      have hrow0 : ∀ k : Fin n, T 0 k.succ = 0 := by
        have hx := eq_zero_of_sum_mul_star hsum
        intro k
        exact congrFun hx k
      -- 第二步：右下块 `C` 正规
      let C : Matrix (Fin n) (Fin n) ℂ := fun a b => T a.succ b.succ
      have hCupper : IsUpperTriangular C := by
        intro a b h
        exact hU a.succ b.succ (by simp only [Fin.val_succ]; omega)
      have hCnormal : IsNormal C := by
        rw [IsNormal]
        ext a b
        have hTij : (Tᴴ * T) a.succ b.succ = (T * Tᴴ) a.succ b.succ := by rw [hN]
        have hL : (Cᴴ * C) a b = (Tᴴ * T) a.succ b.succ := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp only [Matrix.conjTranspose_apply]
          simp only [C, Fin.sum_univ_succ]
          rw [hrow0 a, star_zero, zero_mul, zero_add]
        have hR : (C * Cᴴ) a b = (T * Tᴴ) a.succ b.succ := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp only [Matrix.conjTranspose_apply]
          simp only [C, Fin.sum_univ_succ]
          have hz : T a.succ 0 = 0 := hU a.succ 0 (by simp)
          rw [hz, zero_mul, zero_add]
        exact hL.trans (hTij.trans hR.symm)
      have hC := ih C hCupper hCnormal
      -- 第三步：分情况得 `T i j = 0`
      induction i using Fin.cases with
      | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j' => exact hrow0 j'
      | succ i' =>
          induction j using Fin.cases with
          | zero => exact hU i'.succ 0 (by simp)
          | succ j' =>
              exact hC i' j' (fun h => hij (congrArg Fin.succ h))

/-! ### 5-1 的辅助引理：块对角提升 -/

set_option linter.flexible false in
/-- 若 `A'` 的第一列除 `(0,0)` 外全为零，且右下块 `C` 可被酉矩阵 `U'` 上三角化，
则 `A'` 可被块对角酉矩阵 `V = diag(1, U')` 上三角化。 -/
private lemma schur_block_step (n : ℕ)
    (A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (C : Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ i j : Fin n, C i j = A' i.succ j.succ)
    (U' : Matrix (Fin n) (Fin n) ℂ) (hU' : IsUnitary U')
    (hcol0 : ∀ i : Fin (n + 1), i ≠ 0 → A' i 0 = 0)
    (hCupper : IsUpperTriangular (U'ᴴ * C * U')) :
    ∃ V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      IsUnitary V ∧ IsUpperTriangular (Vᴴ * A' * V) := by
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i =>
    Fin.cases (Fin.cons (1 : ℂ) (fun _ : Fin n => 0))
      (fun i' : Fin n => Fin.cons (0 : ℂ) (fun j' : Fin n => U' i' j')) i
  have hV00 : V 0 0 = 1 := by simp [V]
  have hV0s : ∀ j : Fin n, V 0 j.succ = 0 := by intro j; simp [V]
  have hVs0 : ∀ i : Fin n, V i.succ 0 = 0 := by intro i; simp [V]
  have hVss : ∀ i j : Fin n, V i.succ j.succ = U' i j := by intro i j; simp [V]
  have hVunitary : IsUnitary V := by
    rw [IsUnitary]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    induction i using Fin.cases with
    | zero =>
        induction j using Fin.cases with
        | zero =>
            simp only [Matrix.conjTranspose_apply, Fin.sum_univ_succ]
            simp [V, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero]
        | succ j' =>
            simp only [Matrix.conjTranspose_apply, Fin.sum_univ_succ]
            simp [V, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero]
            exact (Fin.succ_ne_zero j').symm
    | succ i' =>
        induction j using Fin.cases with
        | zero =>
            simp only [Matrix.conjTranspose_apply, Fin.sum_univ_succ]
            simp [V, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ]
        | succ j' =>
            simp only [Matrix.conjTranspose_apply, Fin.sum_univ_succ]
            simp only [V, Fin.cases_zero, Fin.cases_succ, Fin.cons_succ, star_zero,
              zero_mul, zero_add, Fin.succ_inj]
            have h := congrFun (congrFun (show U'ᴴ * U' = 1 from hU') i') j'
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  refine ⟨V, hVunitary, ?_⟩
  have hUA : ∀ (i' k : Fin n), (Vᴴ * A') i'.succ k.succ = (U'ᴴ * C) i' k := by
    intro i' k
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    conv_lhs => rw [Fin.sum_univ_succ]
    simp [hV0s, hVss, hC]
  have hblock : ∀ i' j' : Fin n,
      (Vᴴ * A' * V) i'.succ j'.succ = (U'ᴴ * C * U') i' j' := by
    intro i' j'
    rw [show (Vᴴ * A' * V) i'.succ j'.succ =
        ∑ k, (Vᴴ * A') i'.succ k * V k j'.succ from by
      conv_lhs => rw [Matrix.mul_apply]]
    rw [Fin.sum_univ_succ]
    simp only [hV0s, mul_zero, zero_add, hVss]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [hUA]
  have hcolV : ∀ i' : Fin n, (Vᴴ * A' * V) i'.succ 0 = 0 := by
    intro i'
    rw [show (Vᴴ * A' * V) i'.succ 0 = ∑ k, (Vᴴ * A') i'.succ k * V k 0 from by
      conv_lhs => rw [Matrix.mul_apply]]
    rw [Fin.sum_univ_succ]
    simp [hV00, hVs0]
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    rw [Fin.sum_univ_succ]
    simp only [hV0s, star_zero, zero_mul, zero_add, hVss]
    apply Finset.sum_eq_zero
    intro l _
    rw [hcol0 l.succ (Fin.succ_ne_zero l), mul_zero]
  intro i j hij
  induction i using Fin.cases with
  | zero => simp at hij
  | succ i' =>
      induction j using Fin.cases with
      | zero => exact hcolV i'
      | succ j' =>
          rw [hblock i' j']
          have hij' : j'.val < i'.val := by
            have h := hij
            simp only [Fin.val_succ] at h
            omega
          exact hCupper i' j' hij'

/-- 5-1：每个复矩阵都酉可三角化（Schur 酉三角化）。对维数归纳：
先取单位特征向量并扩充为正交规范基，使第一列为 `μ e₀`；
再对右下块用归纳假设，最后用块对角酉矩阵提升。 -/
theorem p5_1 : p5_1_stmt := by
  intro n
  induction n with
  | zero =>
      intro A
      refine ⟨1, ?_, ?_⟩
      · simp [IsUnitary]
      · intro i
        exact Fin.elim0 i
  | succ n ih =>
      intro A
      -- 第一步：取单位特征向量 `w`
      let T : EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
        Matrix.toEuclideanLin A
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      have hvne : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
      have hvT : T v = μ • v := hv.apply_eq_smul
      let w : EuclideanSpace ℂ (Fin (n + 1)) := (((‖v‖ : ℝ) : ℂ)⁻¹) • v
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg v)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)
      have hAw : A *ᵥ w.ofLp = μ • w.ofLp := by
        have h1 : Matrix.toEuclideanLin A v = μ • v := hvT
        have h2 := congrArg WithLp.ofLp h1
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          WithLp.ofLp_smul] at h2
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, h2, smul_smul, smul_smul]
        congr 1
        rw [mul_comm]
      -- 第二步：把 `w` 扩充为正交规范基 `b`（`b 0 = w`）
      let s : Set (Fin (n + 1)) := {0}
      let v0 : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) := fun _ => w
      have horth : Orthonormal ℂ (s.domRestrict v0) := by
        refine ⟨?_, ?_⟩
        · intro i
          simp [s, v0, hw]
        · intro i j hij
          exact absurd (Subsingleton.elim i j) hij
      have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) =
          Fintype.card (Fin (n + 1)) := by
        simp
      obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ)
        (E := EuclideanSpace ℂ (Fin (n + 1))) hcard (v := v0) (s := s) horth
      have hb0 : b 0 = w := by
        simpa [s, v0] using hb 0 (by simp [s])
      -- 第三步：以 `b` 为列的矩阵 `U` 是酉矩阵，且 `(Uᴴ A U) *ᵥ e₀ = μ • e₀`
      let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.toMatrix b.toBasis
      have hUcol : U *ᵥ Pi.single 0 1 = w.ofLp := by
        rw [Matrix.mulVec_single_one]
        funext i
        rw [Matrix.col_apply]
        have : U i 0 = (b 0).ofLp i := rfl
        rw [this, hb0]
      have hU : IsUnitary U := by
        have hmem : U ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
          (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toMatrix_orthonormalBasis_mem_unitary b
        rw [Matrix.mem_unitaryGroup_iff'] at hmem
        rwa [Matrix.star_eq_conjTranspose] at hmem
      have hA'col : (Uᴴ * A * U) *ᵥ Pi.single 0 1 = μ • Pi.single 0 1 := by
        calc (Uᴴ * A * U) *ᵥ Pi.single 0 1
            = (Uᴴ * A) *ᵥ (U *ᵥ Pi.single 0 1) := (Matrix.mulVec_mulVec _ (Uᴴ * A) U).symm
          _ = (Uᴴ * A) *ᵥ w.ofLp := by rw [hUcol]
          _ = Uᴴ *ᵥ (A *ᵥ w.ofLp) := (Matrix.mulVec_mulVec _ Uᴴ A).symm
          _ = Uᴴ *ᵥ (μ • w.ofLp) := by rw [hAw]
          _ = μ • (Uᴴ *ᵥ w.ofLp) := by rw [Matrix.mulVec_smul]
          _ = μ • (Uᴴ *ᵥ (U *ᵥ Pi.single 0 1)) := by rw [hUcol]
          _ = μ • ((Uᴴ * U) *ᵥ Pi.single 0 1) := by rw [Matrix.mulVec_mulVec]
          _ = μ • Pi.single 0 1 := by rw [hU, Matrix.one_mulVec]
      let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Uᴴ * A * U
      have hcol0 : ∀ i : Fin (n + 1), i ≠ 0 → A' i 0 = 0 := by
        intro i hi
        have h := congrFun hA'col i
        simpa [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply, hi] using h
      -- 第四步：对右下块 `C` 用归纳假设
      let C : Matrix (Fin n) (Fin n) ℂ := fun i j => A' i.succ j.succ
      obtain ⟨U', hU', hCupper⟩ := ih C
      obtain ⟨V, hV, hVupper⟩ :=
        schur_block_step n A' C (fun _ _ => rfl) U' hU' hcol0 hCupper
      -- 第五步：`W = U * V` 酉，且 `Wᴴ A W = Vᴴ A' V` 上三角
      refine ⟨U * V, ?_, ?_⟩
      · rw [IsUnitary, Matrix.conjTranspose_mul]
        calc Vᴴ * Uᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V := by noncomm_ring
          _ = Vᴴ * V := by rw [hU, Matrix.mul_one]
          _ = 1 := hV
      · have hEq : (U * V)ᴴ * A * (U * V) = Vᴴ * A' * V := by
          rw [Matrix.conjTranspose_mul]
          simp only [A']
          noncomm_ring
        rw [hEq]
        exact hVupper

/-! ### 5-3 与 5-4 -/

/-- 若 `U` 酉且 `Uᴴ * A * U` 正规，则 `A` 正规。 -/
private lemma isNormal_of_isNormal_conj {n : ℕ} {U A : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnitary U) (hN : IsNormal (Uᴴ * A * U)) : IsNormal A := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hU' : IsUnitary Uᴴ := by
    rw [IsUnitary, Matrix.conjTranspose_conjTranspose]
    exact hUU
  have hAeq : A = U * (Uᴴ * A * U) * Uᴴ := by
    calc A = 1 * A * 1 := by simp
      _ = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hUU]
      _ = U * (Uᴴ * A * U) * Uᴴ := by noncomm_ring
  rw [hAeq]
  have h := isNormal_conj_of_isNormal hU' hN
  simpa [Matrix.conjTranspose_conjTranspose] using h

/-- 5-3：每个正规矩阵都可酉对角化。由 5-1 取酉三角化，正规性经酉共轭保持，
上三角正规矩阵必为对角矩阵。 -/
theorem p5_3 : p5_3_stmt := by
  intro n A hA
  obtain ⟨U, hU, hUT⟩ := p5_1 n A
  have hN : IsNormal (Uᴴ * A * U) := isNormal_conj_of_isNormal hU hA
  have hOff : ∀ i j : Fin n, i ≠ j → (Uᴴ * A * U) i j = 0 :=
    normal_upperTriangular_offdiag (Uᴴ * A * U) hUT hN
  refine ⟨U, hU, fun i => (Uᴴ * A * U) i i, ?_⟩
  ext i j
  simp only [Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, hOff i j h]

/-- 5-4：矩阵酉可对角化当且仅当它是正规矩阵。 -/
theorem p5_4 : p5_4_stmt := by
  intro n A
  constructor
  · rintro ⟨U, hU, d, hD⟩
    have hN : IsNormal (Uᴴ * A * U) := by
      rw [hD]
      exact isNormal_diagonal d
    exact isNormal_of_isNormal_conj hU hN
  · intro hA
    exact p5_3 n A hA

/-- 第 5 题总命题：`5-1` 至 `5-4` 四小问的合取。 -/
theorem p5 : p5_stmt := ⟨p5_1, p5_2, p5_3, p5_4⟩

end

end awesome_exams.ma111.final.y2024_spring.p5
