module

public import awesome_exams.ma103.final.y2021_fall.p1_e.statement
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2021_fall.p1_e

open scoped Matrix InnerProductSpace

public section

private lemma rot90_apply (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 v = !₂[-(v 1), v 0] := by
  ext i
  fin_cases i <;>
    simp [rot90, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_two]

private lemma rot90_adjoint : rot90.adjoint = -rot90 := by
  rw [rot90, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hmat : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).conjTranspose =
      -(!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose, Matrix.transpose, Matrix.neg_apply]
  rw [hmat]
  exact map_neg (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2))
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)

theorem p1_e : p1_e_stmt := by
  have hnorm : IsNormalOperator rot90 := by
    unfold IsNormalOperator
    rw [rot90_adjoint, mul_neg, neg_mul]
  refine ⟨hnorm, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨μ, hμ⟩ := hb 0
  have key : ∀ (v : EuclideanSpace ℝ (Fin 2)) (μ : ℝ), rot90 v = μ • v → v = 0 := by
    intro v μ hv
    rw [rot90_apply] at hv
    have h0 : -v 1 = μ * v 0 := by
      simpa [PiLp.smul_apply] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hv
    have h1 : v 0 = μ * v 1 := by
      simpa [PiLp.smul_apply] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hv
    have hv0 : v 0 = 0 := by
      have hv1' : v 1 = -(μ * v 0) := by linarith [h0]
      have h' : v 0 = -(μ * (μ * v 0)) := by
        calc
          v 0 = μ * v 1 := h1
          _ = μ * (-(μ * v 0)) := by rw [hv1']
          _ = -(μ * (μ * v 0)) := by ring
      have h : (1 + μ ^ 2) * v 0 = 0 := by
        calc
          (1 + μ ^ 2) * v 0 = v 0 + μ * (μ * v 0) := by ring
          _ = 0 := by linarith [h']
      have hpos : (0 : ℝ) < 1 + μ ^ 2 := by nlinarith [sq_nonneg μ]
      exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hpos)
    have hv1 : v 1 = 0 := by
      rw [hv0, mul_zero] at h0
      linarith [h0]
    ext i
    fin_cases i
    · simpa using hv0
    · simpa using hv1
  exact b.ne_zero 0 (key (b 0) μ hμ)

private theorem exists_orthonormal_eigenbasis_of_normal (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (hE : Module.finrank ℂ E = n) (T : E →ₗ[ℂ] E) (hN : IsNormalOperator T) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E,
      ∀ i : Fin (Module.finrank ℂ E), ∃ μ : ℂ, T (b i) = μ • b i := by
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases hnt : Nontrivial E
    · haveI : Nontrivial E := hnt
      have hN' : T * T.adjoint = T.adjoint * T := hN
      obtain ⟨μ, hμe⟩ := Module.End.exists_eigenvalue T
      let K : Submodule ℂ E := Module.End.eigenspace T μ
      have hKne : K ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hμe
      have hK_T : ∀ x ∈ K, T x ∈ K := by
        intro x hx
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        calc
          T (T x) = T (μ • x) := by rw [hx]
          _ = μ • T x := by rw [map_smul]
      have hK_adj : ∀ x ∈ K, T.adjoint x ∈ K := by
        intro x hx
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        calc
          T (T.adjoint x) = (T * T.adjoint) x := by rw [mul_apply_eq_comp]
          _ = (T.adjoint * T) x := by rw [hN']
          _ = T.adjoint (T x) := by rw [mul_apply_eq_comp]
          _ = T.adjoint (μ • x) := by rw [hx]
          _ = μ • T.adjoint x := by rw [map_smul]
      let U : Submodule ℂ E := Kᗮ
      have hU_T : ∀ x ∈ U, T x ∈ U := by
        intro x hx
        rw [Submodule.mem_orthogonal]
        intro y hy
        have h0 : ⟪T.adjoint y, x⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal K x).mp hx (T.adjoint y) (hK_adj y hy)
        rw [← LinearMap.adjoint_inner_left T x y]
        exact h0
      have hU_adj : ∀ x ∈ U, T.adjoint x ∈ U := by
        intro x hx
        rw [Submodule.mem_orthogonal]
        intro y hy
        have h0 : ⟪T y, x⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal K x).mp hx (T y) (hK_T y hy)
        rw [LinearMap.adjoint_inner_right T y x]
        exact h0
      let R : Module.End ℂ U := T.restrict hU_T
      have hRadj : R.adjoint = T.adjoint.restrict hU_adj := by
        rw [eq_comm, LinearMap.eq_adjoint_iff]
        intro x y
        rw [Submodule.coe_inner, Submodule.coe_inner]
        have hx : ((T.adjoint.restrict hU_adj) x : E) = T.adjoint (x : E) :=
          LinearMap.coe_restrict_apply hU_adj x
        have hy : ((R y : U) : E) = T (y : E) :=
          LinearMap.coe_restrict_apply hU_T y
        rw [hx, hy]
        exact LinearMap.adjoint_inner_left T (y : E) (x : E)
      have hRnormal : IsNormalOperator R := by
        unfold IsNormalOperator
        rw [hRadj]
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        have h := congrArg (fun f : E →ₗ[ℂ] E => f (x : E)) hN'
        simpa [R, mul_apply_eq_comp, LinearMap.coe_restrict_apply] using h
      have hUdim : Module.finrank ℂ U < n := by
        have hsum := Submodule.finrank_add_finrank_orthogonal K
        have hKpos : 0 < Module.finrank ℂ K :=
          lt_of_lt_of_le zero_lt_one (Submodule.one_le_finrank_iff.mpr hKne)
        dsimp [U] at hsum ⊢
        omega
      obtain ⟨bU, hbU⟩ := ih (Module.finrank ℂ U) hUdim U rfl R hRnormal
      let bK : OrthonormalBasis (Fin (Module.finrank ℂ K)) ℂ K := stdOrthonormalBasis ℂ K
      have hsum : Module.finrank ℂ K + Module.finrank ℂ U = Module.finrank ℂ E :=
        Submodule.finrank_add_finrank_orthogonal K
      let e : Fin (Module.finrank ℂ K) ⊕ Fin (Module.finrank ℂ U) ≃ Fin (Module.finrank ℂ E) :=
        finSumFinEquiv.trans (finCongr hsum)
      let v : Fin (Module.finrank ℂ K) ⊕ Fin (Module.finrank ℂ U) → E :=
        Sum.elim (fun i => (bK i : E)) (fun j => (bU j : E))
      have hv_orth : Orthonormal ℂ v := by
        rw [orthonormal_iff_ite]
        intro i j
        cases i with
        | inl i =>
          cases j with
          | inl j =>
            simpa [v, Submodule.coe_inner] using
              (orthonormal_iff_ite.mp bK.orthonormal i j)
          | inr j =>
            simp [v, Submodule.inner_right_of_mem_orthogonal (bK i).2 (bU j).2]
        | inr i =>
          cases j with
          | inl j =>
            simp [v, Submodule.inner_left_of_mem_orthogonal (bK j).2 (bU i).2]
          | inr j =>
            simpa [v, Submodule.coe_inner] using
              (orthonormal_iff_ite.mp bU.orthonormal i j)
      let w : Fin (Module.finrank ℂ E) → E := v ∘ e.symm
      have hw_orth : Orthonormal ℂ w := hv_orth.comp e.symm e.symm.injective
      let b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E :=
        OrthonormalBasis.mkOfOrthogonalEqBot hw_orth (by
          rw [Submodule.eq_bot_iff]
          intro x hx
          let k : E := K.starProjection x
          let u : E := Kᗮ.starProjection x
          have hkmem : k ∈ K := K.starProjection_apply_mem x
          have humem : u ∈ U := Kᗮ.starProjection_apply_mem x
          have hxdecomp : k + u = x := by simp [k, u]
          have hxk : ∀ i : Fin (Module.finrank ℂ K), ⟪bK i, (⟨k, hkmem⟩ : K)⟫_ℂ = 0 := by
            intro i
            have hi : ⟪w (e (Sum.inl i)), x⟫_ℂ = 0 :=
              (Submodule.mem_orthogonal _ x).mp hx _ (Submodule.subset_span ⟨e (Sum.inl i), rfl⟩)
            have hwi : w (e (Sum.inl i)) = (bK i : E) := by simp [w, v]
            rw [hwi, ← hxdecomp, inner_add_right,
              Submodule.inner_right_of_mem_orthogonal (bK i).2 humem, add_zero] at hi
            simpa [Submodule.coe_inner] using hi
          have hk0 : k = 0 := by
            have hksub : (⟨k, hkmem⟩ : K) = 0 := by
              rw [← bK.sum_repr ⟨k, hkmem⟩]
              apply Finset.sum_eq_zero
              intro i _
              rw [bK.repr_apply_apply, hxk i, zero_smul]
            exact congrArg Subtype.val hksub
          have hxu : ∀ j : Fin (Module.finrank ℂ U), ⟪bU j, (⟨u, humem⟩ : U)⟫_ℂ = 0 := by
            intro j
            have hj : ⟪w (e (Sum.inr j)), x⟫_ℂ = 0 :=
              (Submodule.mem_orthogonal _ x).mp hx _ (Submodule.subset_span ⟨e (Sum.inr j), rfl⟩)
            have hwj : w (e (Sum.inr j)) = (bU j : E) := by simp [w, v]
            rw [hwj, ← hxdecomp, inner_add_right,
              Submodule.inner_left_of_mem_orthogonal hkmem (bU j).2, zero_add] at hj
            simpa [Submodule.coe_inner] using hj
          have hu0 : u = 0 := by
            have husub : (⟨u, humem⟩ : U) = 0 := by
              rw [← bU.sum_repr ⟨u, humem⟩]
              apply Finset.sum_eq_zero
              intro j _
              rw [bU.repr_apply_apply, hxu j, zero_smul]
            exact congrArg Subtype.val husub
          rw [← hxdecomp, hk0, hu0, add_zero])
      refine ⟨b, ?_⟩
      intro i
      have hbi : b i = w i := by simp [b]
      rw [hbi]
      cases h : e.symm i with
      | inl k =>
        refine ⟨μ, ?_⟩
        have hwk : w i = (bK k : E) := by simp [w, v, h]
        rw [hwk]
        exact Module.End.mem_eigenspace_iff.mp (bK k).2
      | inr j =>
        obtain ⟨ν, hν⟩ := hbU j
        refine ⟨ν, ?_⟩
        have hwj : w i = (bU j : E) := by simp [w, v, h]
        rw [hwj]
        have := congrArg (fun z : U => (z : E)) hν
        simpa [R, LinearMap.coe_restrict_apply, Submodule.coe_smul] using this
    · haveI : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
      refine ⟨stdOrthonormalBasis ℂ E, ?_⟩
      intro i
      exact ⟨0, Subsingleton.elim _ _⟩

theorem p1_e_complex : p1_e_complex_stmt := by
  intro E _ _ _ T hN
  exact exists_orthonormal_eigenbasis_of_normal (Module.finrank ℂ E) E rfl T hN

end

end awesome_exams.ma103.final.y2021_fall.p1_e
