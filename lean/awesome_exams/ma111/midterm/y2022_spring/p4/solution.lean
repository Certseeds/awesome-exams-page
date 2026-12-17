module

public import awesome_exams.ma111.midterm.y2022_spring.p4.statement

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

open Polynomial Module

namespace awesome_exams.ma111.midterm.y2022_spring.p4

public section

/-!
# 2022 春 高等代数 II 期中 第 4 题：解答

题面：证明任意 `n` 阶复数域上的可逆矩阵 `A` 都存在平方根。

证明思路：
1. 先把矩阵问题化为线性变换问题：`A.det ≠ 0` 蕴含 `A.mulVecLin` 单射。
2. 在有限维复向量空间上对维数做强归纳：取 `f` 的特征值 `μ ≠ 0`（可逆 + 非零特征向量）；
   将空间分解为广义特征子空间 `V₀ = genEigenspace f μ ⊤` 与其补空间 `W = ⨆_{ν≠μ} genEigenspace f ν ⊤`
   的直和。`f` 保持两个子空间。
3. 在 `V₀` 上 `f = μ·1 + N`，`N` 幂零；由多项式递推 `P_{m+1} = (X - P_m²)/2` 构造 `(1+N')`
   的平方根（`N' = μ⁻¹N`），再乘上 `μ₀`（`μ₀² = μ`），得到 `V₀` 上的平方根。
4. 在 `W` 上 `f` 仍单射且 `dim W < dim V`，由归纳假设得到平方根；再用直和分解拼接。
5. 最后通过 `Matrix.toLin'`/`LinearMap.toMatrix'` 把线性变换的平方根转回矩阵平方根。
-/

/-! ## Nilpotent square root lemma -/

private noncomputable def sqrtPoly : ℕ → ℂ[X]
  | 0 => 0
  | m + 1 => C (1 / 2 : ℂ) * (X - (sqrtPoly m) ^ 2)

private lemma sqrtPoly_zero : sqrtPoly 0 = 0 := rfl

private lemma sqrtPoly_succ (m : ℕ) :
    sqrtPoly (m + 1) = C (1 / 2 : ℂ) * (X - (sqrtPoly m) ^ 2) := rfl

private lemma X_dvd_sqrtPoly (m : ℕ) : (X : ℂ[X]) ∣ sqrtPoly m := by
  induction m with
  | zero => simp [sqrtPoly]
  | succ m ih =>
    rw [sqrtPoly_succ]
    apply dvd_mul_of_dvd_right
    have h : (X : ℂ[X]) ∣ (sqrtPoly m) ^ 2 := by
      obtain ⟨q, hq⟩ := ih
      exact ⟨q * sqrtPoly m, by rw [hq]; ring⟩
    exact dvd_sub dvd_rfl h

private lemma X_pow_dvd_sqrtPoly_sub (m : ℕ) :
    (X : ℂ[X]) ^ (m + 1) ∣ sqrtPoly (m + 1) - sqrtPoly m := by
  induction m with
  | zero =>
    rw [sqrtPoly_succ, sqrtPoly_zero, pow_one]
    refine ⟨C (1 / 2 : ℂ), ?_⟩
    simp
  | succ m ih =>
    have heq : sqrtPoly (m + 2) - sqrtPoly (m + 1)
        = -(C (1 / 2 : ℂ) * ((sqrtPoly (m + 1) - sqrtPoly m) *
            (sqrtPoly (m + 1) + sqrtPoly m))) := by
      change C (1 / 2 : ℂ) * (X - (sqrtPoly (m + 1)) ^ 2)
          - C (1 / 2 : ℂ) * (X - (sqrtPoly m) ^ 2)
        = -(C (1 / 2 : ℂ) * ((sqrtPoly (m + 1) - sqrtPoly m) *
            (sqrtPoly (m + 1) + sqrtPoly m)))
      ring
    rw [heq]
    obtain ⟨q, hq⟩ := ih
    have h2 : (X : ℂ[X]) ∣ sqrtPoly (m + 1) + sqrtPoly m :=
      dvd_add (X_dvd_sqrtPoly (m + 1)) (X_dvd_sqrtPoly m)
    obtain ⟨r, hr⟩ := h2
    refine ⟨-(C (1 / 2 : ℂ) * (q * r)), ?_⟩
    rw [pow_succ, hq, hr]
    ring

private lemma sqrtPoly_eval_succ_eq {A : Type*} [Ring A] [Algebra ℂ A] (N : A)
    (k : ℕ) (hk : N ^ k = 0) :
    Polynomial.aeval N (sqrtPoly (k + 1)) = Polynomial.aeval N (sqrtPoly k) := by
  have h : Polynomial.aeval N (sqrtPoly (k + 1) - sqrtPoly k) = 0 := by
    obtain ⟨q, hq⟩ := X_pow_dvd_sqrtPoly_sub k
    rw [hq, map_mul, map_pow, Polynomial.aeval_X, pow_succ, hk]
    simp
  rwa [map_sub, sub_eq_zero] at h

private theorem exists_sqrt_one_add_nilpotent {A : Type*} [Ring A] [Algebra ℂ A] (N : A)
    (hN : IsNilpotent N) : ∃ S : A, S ^ 2 = 1 + N := by
  obtain ⟨k, hk⟩ := hN
  set S : A := Polynomial.aeval N (sqrtPoly k) with hSdef
  have hstep : S = (1 / 2 : ℂ) • (N - S ^ 2) := by
    calc S = Polynomial.aeval N (sqrtPoly (k + 1)) :=
          hSdef.trans (sqrtPoly_eval_succ_eq N k hk).symm
      _ = Polynomial.aeval N (C (1 / 2 : ℂ) * (X - (sqrtPoly k) ^ 2)) := by
          rw [sqrtPoly_succ k]
      _ = (1 / 2 : ℂ) • (N - S ^ 2) := by
          simp only [map_mul, map_sub, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            ← hSdef]
          rw [Algebra.smul_def]
  have h2S : (2 : ℂ) • S = N - S ^ 2 := by
    have := congrArg (fun x : A => (2 : ℂ) • x) hstep
    have hc : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
    simpa [smul_smul, hc] using this
  have htwo : (2 : ℂ) • S = S + S := by
    rw [Algebra.smul_def, map_ofNat, two_mul]
  refine ⟨1 + S, ?_⟩
  calc
    (1 + S) ^ 2 = 1 + S + S + S ^ 2 := by noncomm_ring
    _ = 1 + (S + S) + S ^ 2 := by noncomm_ring
    _ = 1 + ((2 : ℂ) • S) + S ^ 2 := by rw [htwo]
    _ = 1 + (N - S ^ 2) + S ^ 2 := by rw [h2S]
    _ = 1 + N := by noncomm_ring

/-! ## Gluing square roots across a direct sum decomposition -/

section Gluing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private lemma prodEquiv_conj_prodMap {W₁ W₂ : Submodule ℂ V} (h : IsCompl W₁ W₂)
    (f : Module.End ℂ V) (hf₁ : ∀ x ∈ W₁, f x ∈ W₁) (hf₂ : ∀ x ∈ W₂, f x ∈ W₂) :
    (Submodule.prodEquivOfIsCompl W₁ W₂ h).conj
      ((f.restrict hf₁).prodMap (f.restrict hf₂)) = f := by
  apply LinearMap.ext
  intro x
  rw [LinearEquiv.conj_apply_apply]
  let φ := Submodule.prodEquivOfIsCompl W₁ W₂ h
  let p : W₁ := (φ.symm x).1
  let q : W₂ := (φ.symm x).2
  have hpq : (p : V) + (q : V) = x := by
    have hx : φ (p, q) = x := by
      have h := φ.apply_symm_apply x
      rwa [show φ.symm x = (p, q) from rfl] at h
    rw [Submodule.coe_prodEquivOfIsCompl'] at hx
    exact hx
  have hcomp : φ ((f.restrict hf₁).prodMap (f.restrict hf₂) (p, q))
      = (f.restrict hf₁ p : V) + (f.restrict hf₂ q : V) := by
    rw [LinearMap.prodMap_apply]
    exact Submodule.coe_prodEquivOfIsCompl' W₁ W₂ h _
  rw [show (φ.symm x) = (p, q) from rfl]
  rw [hcomp]
  have hp : ((f.restrict hf₁ p : W₁) : V) = f (p : V) := by
    rw [LinearMap.restrict_apply]
  have hq : ((f.restrict hf₂ q : W₂) : V) = f (q : V) := by
    rw [LinearMap.restrict_apply]
  rw [hp, hq, ← map_add, hpq]

private lemma sq_conj_prodMap {W₁ W₂ : Submodule ℂ V} (h : IsCompl W₁ W₂)
    (f : Module.End ℂ V) (hf₁ : ∀ x ∈ W₁, f x ∈ W₁) (hf₂ : ∀ x ∈ W₂, f x ∈ W₂)
    (g₁ : Module.End ℂ W₁) (g₂ : Module.End ℂ W₂)
    (hg₁ : g₁ ^ 2 = f.restrict hf₁) (hg₂ : g₂ ^ 2 = f.restrict hf₂) :
    ∃ g : Module.End ℂ V, g ^ 2 = f := by
  let φ := Submodule.prodEquivOfIsCompl W₁ W₂ h
  let G : Module.End ℂ (W₁ × W₂) := g₁.prodMap g₂
  have hG2 : G ^ 2 = (g₁ ^ 2).prodMap (g₂ ^ 2) := by
    rw [pow_two, pow_two, pow_two]
    exact LinearMap.prodMap_mul g₁ g₁ g₂ g₂
  refine ⟨φ.conj G, ?_⟩
  have hg2 : (φ.conj G) ^ 2 = φ.conj (G ^ 2) := by
    rw [pow_two, pow_two]
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearEquiv.conj_comp]
  rw [hg2, hG2, hg₁, hg₂]
  exact prodEquiv_conj_prodMap h f hf₁ hf₂

end Gluing

/-! ## Endomorphism square root by induction on dimension -/

private lemma end_exists_sqrt_aux :
    ∀ n : ℕ, ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      finrank ℂ V = n → ∀ f : Module.End ℂ V, Function.Injective f →
        ∃ g : Module.End ℂ V, g ^ 2 = f := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hV f hf
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have hfr : finrank ℂ V = 0 := by omega
      haveI : Subsingleton V := finrank_zero_iff.mp hfr
      have hfzero : f = 0 := by
        ext x
        have hx : x = 0 := Subsingleton.elim x 0
        simp [hx]
      exact ⟨0, by rw [hfzero, pow_two, zero_mul]⟩
    · haveI : Nontrivial V := finrank_pos_iff.mp (by rw [hV]; exact hn)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
      have hμ0 : μ ≠ 0 := by
        intro h
        obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
        have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
        have hfv : f v = 0 := by
          rw [hv.apply_eq_smul, h, zero_smul]
        exact hv0 (hf (hfv.trans (map_zero f).symm))
      let V0 : Submodule ℂ V := f.genEigenspace μ ⊤
      let W : Submodule ℂ V := ⨆ (ν : ℂ) (_ : ν ≠ μ), f.genEigenspace ν ⊤
      -- `f` preserves `V0` and `W`
      have hV0inv : ∀ x ∈ V0, f x ∈ V0 := by
        intro x hx
        exact Module.End.mapsTo_genEigenspace_of_comm (Commute.refl f) μ (⊤ : ℕ∞) hx
      have hWmap : Submodule.map f W ≤ W := by
        change Submodule.map f (⨆ (ν : ℂ), ⨆ (_ : ν ≠ μ), f.genEigenspace ν ⊤) ≤ W
        rw [Submodule.map_iSup]
        refine iSup_le fun ν => ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun hν => ?_
        calc Submodule.map f (f.genEigenspace ν ⊤)
            ≤ f.genEigenspace ν ⊤ := by
              simpa using Module.End.map_genEigenspace_le (f := f) (g := f) (φ := f)
                (by rfl) ν (⊤ : ℕ∞)
          _ ≤ W := le_iSup_of_le ν (le_iSup_of_le hν le_rfl)
      have hWinv : ∀ x ∈ W, f x ∈ W := by
        have hWmap' : W ≤ Submodule.comap f W := (Submodule.map_le_iff_le_comap).mp hWmap
        intro x hx
        exact Submodule.mem_comap.mp (hWmap' hx)
      -- direct sum decomposition
      have hcompl : IsCompl V0 W := by
        constructor
        · have h := Module.End.independent_genEigenspace f (⊤ : ℕ∞) μ
          simpa [V0, W] using h
        · rw [codisjoint_iff]
          have htop : (⨆ ν : ℂ, f.genEigenspace ν (⊤ : ℕ∞)) = ⊤ := by
            simpa only [Module.End.maxGenEigenspace] using
              Module.End.iSup_maxGenEigenspace_eq_top f
          rw [← iSup_split_single (fun ν : ℂ => f.genEigenspace ν (⊤ : ℕ∞)) μ]
          exact htop
      -- `V0` is nonzero: it contains an eigenvector
      have hV0ne : V0 ≠ ⊥ := by
        obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
        have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
        have hvV0 : v ∈ V0 := by
          have hv1 : v ∈ f.genEigenspace μ (1 : ℕ∞) := (Module.End.hasEigenvector_iff.mp hv).1
          exact (f.genEigenspace μ).monotone le_top hv1
        intro hbot
        exact hv0 (by simpa [hbot] using hvV0)
      have hV0pos : 0 < finrank ℂ V0 := by
        refine Nat.pos_of_ne_zero fun h0 => hV0ne ?_
        exact (Submodule.finrank_eq_zero).mp h0
      -- square root on the generalized eigenspace `V0`
      have hV0sq : ∃ g0 : Module.End ℂ V0, g0 ^ 2 = f.restrict hV0inv := by
        have hcomm : Commute f (f - μ • 1) := by
          have h := Algebra.mul_sub_algebraMap_commutes f μ
          rw [Algebra.algebraMap_eq_smul_one] at h
          exact h
        have hNinv : ∀ x ∈ V0, (f - μ • 1) x ∈ V0 := by
          intro x hx
          exact Module.End.mapsTo_genEigenspace_of_comm hcomm μ (⊤ : ℕ∞) hx
        let N : Module.End ℂ V0 := (f - μ • 1).restrict hNinv
        have hNnilp : IsNilpotent N :=
          Module.End.isNilpotent_restrict_genEigenspace_top f μ hNinv
        let N' : Module.End ℂ V0 := (μ⁻¹ : ℂ) • N
        have hN'nilp : IsNilpotent N' := hNnilp.smul (μ⁻¹ : ℂ)
        obtain ⟨S, hS⟩ := exists_sqrt_one_add_nilpotent N' hN'nilp
        obtain ⟨μ0, hμ0sq⟩ := IsAlgClosed.isSquare μ
        have hμ0sq' : μ0 ^ 2 = μ := by rw [pow_two, hμ0sq]
        let g0 : Module.End ℂ V0 := μ0 • S
        have hfV0eq : f.restrict hV0inv = μ • 1 + N := by
          ext x
          simp [N, LinearMap.restrict_apply]
        have hg0 : g0 ^ 2 = f.restrict hV0inv := by
          have hsq : g0 ^ 2 = μ • (1 + N') := by
            calc g0 ^ 2 = (μ0 • S) ^ 2 := rfl
              _ = (μ0 ^ 2) • (S ^ 2) := by rw [_root_.smul_pow]
              _ = μ • (1 + N') := by rw [hμ0sq', hS]
          rw [hsq]
          calc μ • (1 + N') = μ • 1 + μ • N' := by rw [smul_add]
            _ = μ • 1 + N := by
                congr 1
                change μ • ((μ⁻¹ : ℂ) • N) = N
                rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]
            _ = f.restrict hV0inv := hfV0eq.symm
        exact ⟨g0, hg0⟩
      -- square root on the complementary summand `W`, by induction
      have hWlt : finrank ℂ W < n := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
        rw [hV] at hsum
        omega
      let fW : Module.End ℂ W := f.restrict hWinv
      have hfW : Function.Injective fW := by
        intro x y hxy
        apply Subtype.ext
        apply hf
        have hx := congrArg (fun z : W => (z : V)) hxy
        simpa [fW, LinearMap.restrict_apply] using hx
      obtain ⟨gW, hgW⟩ := ih (finrank ℂ W) hWlt W rfl fW hfW
      obtain ⟨g0, hg0⟩ := hV0sq
      exact sq_conj_prodMap hcompl f hV0inv hWinv g0 gW hg0 hgW

private theorem end_exists_sqrt (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (hf : Function.Injective f) :
    ∃ g : Module.End ℂ V, g ^ 2 = f :=
  end_exists_sqrt_aux (finrank ℂ V) V rfl f hf



private theorem matrix_exists_sqrt (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.det ≠ 0) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, B ^ 2 = A := by
  let f : Module.End ℂ (Fin n → ℂ) := A.mulVecLin
  have hf : Function.Injective f := by
    change Function.Injective A.mulVec
    exact Matrix.mulVec_injective_of_det_ne_zero (M := A) hA
  obtain ⟨g, hg⟩ := end_exists_sqrt (Fin n → ℂ) f hf
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have hgg : g * g = A.mulVecLin := by
    rw [← pow_two, hg]
  calc (LinearMap.toMatrix' g) ^ 2 = LinearMap.toMatrix' g * LinearMap.toMatrix' g :=
        pow_two _
    _ = LinearMap.toMatrix' (g * g) := (LinearMap.toMatrix'_mul g g).symm
    _ = LinearMap.toMatrix' (A.mulVecLin) := by rw [hgg]
    _ = A := by
          rw [← Matrix.toLin'_apply' A, LinearMap.toMatrix'_toLin']

/-- 第 4 题：任意 `n` 阶（`0 < n`）复数域上的可逆矩阵 `A` 都存在平方根。 -/
theorem p4 : p4_stmt := by
  intro n _ A hA
  exact matrix_exists_sqrt n A hA

end

end awesome_exams.ma111.midterm.y2022_spring.p4
