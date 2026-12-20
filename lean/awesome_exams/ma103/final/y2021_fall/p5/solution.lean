module

public import awesome_exams.ma103.final.y2021_fall.p5.statement
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2021_fall.p5

open scoped InnerProductSpace

public section

private lemma isometry_forward {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (hI : IsIsometryOperator T) :
    IsNormalOperator T ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue T μ → ‖μ‖ = 1 := by
  have hInner : ∀ x y : E, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ :=
    (LinearMap.norm_map_iff_inner_map_map T).mp hI
  have hcomp1 : T.adjoint * T = 1 := by
    ext x
    change T.adjoint (T x) = x
    refine ext_inner_right ℂ fun y => ?_
    rw [LinearMap.adjoint_inner_left, hInner x y]
  have hinj : Function.Injective T := by
    intro x y hxy
    have h := hI (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at h
    have h0 : ‖x - y‖ = 0 := h.symm
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective (f := T)).mp hinj
  have hcomp2 : T * T.adjoint = 1 := by
    ext y
    change T (T.adjoint y) = y
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : T.adjoint (T x) = x := by
      have := congrArg (fun f : E →ₗ[ℂ] E => f x) hcomp1
      simpa using this
    exact congrArg (fun z : E => T z) hx
  refine ⟨?_, ?_⟩
  · unfold IsNormalOperator
    exact hcomp2.trans hcomp1.symm
  · intro μ hμ
    obtain ⟨v, hvmem, hvne⟩ := hμ.exists_hasEigenvector
    have hTv : T v = μ • v := Module.End.mem_eigenspace_iff.mp hvmem
    have hnorm : ‖T v‖ = ‖v‖ := hI v
    rw [hTv, norm_smul] at hnorm
    have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hvne
    have hmul : ‖μ‖ * ‖v‖ = 1 * ‖v‖ := by simpa using hnorm
    exact mul_right_cancel₀ hvnorm hmul

private theorem isometry_of_normal_eigenvalues (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (hE : Module.finrank ℂ E = n) (T : E →ₗ[ℂ] E) (hN : IsNormalOperator T)
    (hμ : ∀ μ : ℂ, Module.End.HasEigenvalue T μ → ‖μ‖ = 1) :
    IsIsometryOperator T := by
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
      have hRμ : ∀ ν : ℂ, Module.End.HasEigenvalue R ν → ‖ν‖ = 1 := by
        intro ν hν
        obtain ⟨u, humem, hune⟩ := hν.exists_hasEigenvector
        have huE : (u : E) ≠ 0 := by
          intro h0
          exact hune (Subtype.ext h0)
        have hRapp : R u = ν • u := Module.End.mem_eigenspace_iff.mp humem
        have hTapp : T (u : E) = ν • (u : E) := by
          have := congrArg (fun z : U => (z : E)) hRapp
          simpa [R, LinearMap.coe_restrict_apply, Submodule.coe_smul] using this
        have hmem : (u : E) ∈ Module.End.eigenspace T ν :=
          Module.End.mem_eigenspace_iff.mpr hTapp
        exact hμ ν (Module.End.hasEigenvalue_of_hasEigenvector ⟨hmem, huE⟩)
      have hUdim : Module.finrank ℂ U < n := by
        have hsum := Submodule.finrank_add_finrank_orthogonal K
        have hKpos : 0 < Module.finrank ℂ K :=
          lt_of_lt_of_le zero_lt_one (Submodule.one_le_finrank_iff.mpr hKne)
        dsimp [U] at hsum ⊢
        omega
      have hRiso : IsIsometryOperator R :=
        ih (Module.finrank ℂ U) hUdim U rfl R hRnormal hRμ
      intro x
      let k : E := K.starProjection x
      let w : E := Kᗮ.starProjection x
      have hkmem : k ∈ K := K.starProjection_apply_mem x
      have hwmem : w ∈ Kᗮ := Kᗮ.starProjection_apply_mem x
      have hxdecomp : k + w = x := by
        simp [k, w]
      have horth_kw : ⟪k, w⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hkmem hwmem
      have hnorm_x : ‖x‖ * ‖x‖ = ‖k‖ * ‖k‖ + ‖w‖ * ‖w‖ := by
        have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero k w horth_kw
        rwa [hxdecomp] at h
      have hTx : T x = T k + T w := by
        rw [← hxdecomp, map_add]
      have horth_Tkw : ⟪T k, T w⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (hK_T k hkmem) (hU_T w hwmem)
      have hnorm_Tx : ‖T x‖ * ‖T x‖ =
          ‖T k‖ * ‖T k‖ + ‖T w‖ * ‖T w‖ := by
        have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (T k) (T w) horth_Tkw
        rw [hTx]
        exact h
      have hTk : T k = μ • k := Module.End.mem_eigenspace_iff.mp hkmem
      have hTknorm : ‖T k‖ = ‖k‖ := by
        rw [hTk, norm_smul, hμ μ hμe, one_mul]
      have hTw_norm : ‖T w‖ = ‖w‖ := by
        let wU : U := ⟨w, hwmem⟩
        have hRw : ((R wU : U) : E) = T w := by
          simp [R, wU, LinearMap.coe_restrict_apply]
        have hnormw : ‖wU‖ = ‖w‖ := by
          simp [wU]
        have hnormRw : ‖R wU‖ = ‖T w‖ := by
          simp [hRw]
        calc
          ‖T w‖ = ‖R wU‖ := hnormRw.symm
          _ = ‖wU‖ := hRiso wU
          _ = ‖w‖ := hnormw
      have hsq : ‖T x‖ * ‖T x‖ = ‖x‖ * ‖x‖ := by
        rw [hnorm_Tx, hnorm_x, hTknorm, hTw_norm]
      have hsq' : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
        simpa [sq] using hsq
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq'
    · haveI : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
      intro x
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx]
      simp

theorem p5 : p5_stmt := by
  intro E _ _ _ T
  constructor
  · intro hI
    exact isometry_forward T hI
  · rintro ⟨hN, hμ⟩
    exact isometry_of_normal_eigenvalues (Module.finrank ℂ E) E rfl T hN hμ

end

end awesome_exams.ma103.final.y2021_fall.p5
