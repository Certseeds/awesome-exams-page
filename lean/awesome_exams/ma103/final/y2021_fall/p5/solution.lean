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

private lemma leftShift_mem (x : l2Seq) : Memℓp (fun n : ℕ => x (n + 1)) 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have hx : Summable (fun n : ℕ => ‖x n‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff hp).mp x.2
  exact (summable_nat_add_iff 1).mpr hx

private noncomputable def leftShiftLin : l2Seq →ₗ[ℂ] l2Seq where
  toFun x := ⟨fun n : ℕ => x (n + 1), leftShift_mem x⟩
  map_add' x y := by ext n; rfl
  map_smul' c x := by ext n; simp

private noncomputable def leftShift : l2Seq →L[ℂ] l2Seq :=
  leftShiftLin.mkContinuous 1 fun x => by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [one_mul, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    apply Real.rpow_le_rpow
    · exact tsum_nonneg fun n => Real.rpow_nonneg (norm_nonneg _) _
    · have hx : Summable (fun n : ℕ => ‖x n‖ ^ (2 : ENNReal).toReal) :=
        (memℓp_gen_iff hp).mp x.2
      have hl : (∑' n : ℕ, ‖leftShiftLin x n‖ ^ (2 : ENNReal).toReal) =
          ∑' n : ℕ, ‖x (n + 1)‖ ^ (2 : ENNReal).toReal := rfl
      rw [hl, hx.tsum_eq_zero_add]
      have h0 : 0 ≤ ‖x 0‖ ^ (2 : ENNReal).toReal := Real.rpow_nonneg (norm_nonneg _) _
      linarith
    · positivity

private lemma rightShift_adjoint_eq_leftShift : rightShift.adjoint = leftShift := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : Summable (fun n : ℕ => ⟪x n, rightShift y n⟫_ℂ) :=
    lp.summable_inner x (rightShift y)
  have hzero : ⟪x 0, rightShift y 0⟫_ℂ = 0 := by
    have : rightShift y 0 = 0 := rfl
    simp [this]
  rw [hsum.tsum_eq_zero_add, hzero, zero_add]
  rfl

theorem p5_infinite : p5_infinite_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hfin
    haveI : FiniteDimensional ℂ l2Seq := hfin
    let N : ℕ := Module.finrank ℂ l2Seq + 1
    let v : Fin N → l2Seq := fun i => lp.single 2 (i : ℕ) (1 : ℂ)
    have hli : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h := congrArg (fun z : l2Seq => z (i : ℕ)) hc
      simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Finset.sum_apply,
        Pi.smul_apply, Pi.zero_apply, v, lp.single_apply] at h
      have hsum : ∑ j : Fin N, c j * (Pi.single (M := fun _ : ℕ => ℂ) (j : ℕ) (1 : ℂ) (i : ℕ)) =
          c i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          have hne : (i : ℕ) ≠ (j : ℕ) := fun heq => hji (Fin.ext heq.symm)
          simp [Pi.single_eq_of_ne hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simpa [smul_eq_mul] using (hsum.symm.trans h)
    have hle : Fintype.card (Fin N) ≤ Module.finrank ℂ l2Seq :=
      hli.fintype_card_le_finrank
    simp [N] at hle
  · intro x
    exact rightShiftₗᵢ.norm_map x
  · intro hnorm
    rw [IsNormalContinuousOperator, rightShift_adjoint_eq_leftShift] at hnorm
    let e0 : l2Seq := lp.single 2 0 (1 : ℂ)
    have h := congrArg (fun f : l2Seq →L[ℂ] l2Seq => f e0 0) hnorm
    have hL : (rightShift.comp leftShift) e0 0 = 0 := rfl
    have hR : (leftShift.comp rightShift) e0 0 = 1 := by
      change rightShift e0 1 = 1
      change e0 0 = 1
      simp [e0, lp.single_apply]
    rw [hL, hR] at h
    exact zero_ne_one h
  · intro μ hμ
    obtain ⟨v, hvmem, hvne⟩ := hμ.exists_hasEigenvector
    have hTv : rightShift v = μ • v := Module.End.mem_eigenspace_iff.mp hvmem
    have h0 : 0 = μ * v 0 := by
      have := congrArg (fun z : l2Seq => z 0) hTv
      simpa [rightShift, rightShiftₗᵢ, lp.coeFn_smul, smul_eq_mul] using this
    have hsucc : ∀ n : ℕ, v n = μ * v (n + 1) := by
      intro n
      have := congrArg (fun z : l2Seq => z (n + 1)) hTv
      simpa [rightShift, rightShiftₗᵢ, lp.coeFn_smul, smul_eq_mul] using this
    have hv0 : v = 0 := by
      ext n
      by_cases hμ0 : μ = 0
      · have := hsucc n
        rw [hμ0, zero_mul] at this
        simpa using this
      · induction n with
        | zero =>
          exact (mul_eq_zero.mp h0.symm).resolve_left hμ0
        | succ k ih =>
          have hk : μ * v (k + 1) = 0 := by
            rw [← hsucc k]
            simpa using ih
          exact (mul_eq_zero.mp hk).resolve_left hμ0
    exact hvne hv0

end

end awesome_exams.ma103.final.y2021_fall.p5
