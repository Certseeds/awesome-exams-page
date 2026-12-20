module

public import awesome_exams.ma103.final.y2021_fall.p3.statement
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2021_fall.p3

open scoped InnerProductSpace

public section

theorem p3 : p3_stmt := by
  intro 𝕜 E _ _ _ _ T hT U hU
  haveI : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  haveI : CompleteSpace U := FiniteDimensional.completeSpace 𝕜 U
  let A : Module.End 𝕜 U := T.restrict hU
  let B : Module.End 𝕜 U :=
    (U.orthogonalProjectionOnto : E →ₗ[𝕜] U).comp (T.adjoint.comp U.subtype)
  have hB : B = A.adjoint := by
    rw [LinearMap.eq_adjoint_iff]
    intro x y
    rw [Submodule.coe_inner, Submodule.coe_inner]
    have h1 : ⟪((B x : U) : E), (y : E)⟫_𝕜 = ⟪T.adjoint (x : E), (y : E)⟫_𝕜 :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := U) y (T.adjoint (x : E))
    have h2 : ((A y : U) : E) = T (y : E) := rfl
    rw [h1, h2]
    exact LinearMap.adjoint_inner_left T (y : E) (x : E)
  have hnormal : ∀ x y : E, ⟪T x, T y⟫_𝕜 = ⟪T.adjoint x, T.adjoint y⟫_𝕜 := by
    intro x y
    rw [← LinearMap.adjoint_inner_right T x (T y)]
    have hTy : T.adjoint (T y) = T (T.adjoint y) := by
      simpa [Module.End.mul_eq_comp] using
        congrArg (fun f : Module.End 𝕜 E => f y) hT.symm
    rw [hTy]
    rw [LinearMap.adjoint_inner_left T (T.adjoint y) x]
  let b : OrthonormalBasis (Fin (Module.finrank 𝕜 U)) 𝕜 U := stdOrthonormalBasis 𝕜 U
  let w : Fin (Module.finrank 𝕜 U) → E := fun i =>
    T.adjoint (b i : E) - U.starProjection (T.adjoint (b i : E))
  have hwm : ∀ i, w i ∈ Uᗮ := fun i => U.sub_starProjection_mem_orthogonal _
  have horthU : ∀ i, ((B (b i) : U) : E) = U.starProjection (T.adjoint (b i : E)) := by
    intro i; rfl
  have hdec : ∀ i, T.adjoint (b i : E) = ((B (b i) : U) : E) + w i := by
    intro i
    simp only [w, horthU]
    abel
  have hterm : ∀ i, ⟪w i, w i⟫_𝕜 =
      ⟪T (b i : E), T (b i : E)⟫_𝕜 - ⟪((B (b i) : U) : E), ((B (b i) : U) : E)⟫_𝕜 := by
    intro i
    have hnorm := hnormal (b i : E) (b i : E)
    rw [hdec i] at hnorm
    have hcross1 : ⟪((B (b i) : U) : E), w i⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal U (w i)).mp (hwm i) ((B (b i) : U) : E)
        (Submodule.coe_mem _)
    have hcross2 : ⟪w i, ((B (b i) : U) : E)⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal' U (w i)).mp (hwm i) ((B (b i) : U) : E)
        (Submodule.coe_mem _)
    have hnorm' : ⟪T (b i : E), T (b i : E)⟫_𝕜 =
        ⟪((B (b i) : U) : E), ((B (b i) : U) : E)⟫_𝕜 + ⟪w i, w i⟫_𝕜 := by
      simp only [inner_add_left, inner_add_right, hcross1, hcross2, add_zero, zero_add] at hnorm
      exact hnorm
    rw [hnorm']
    ring
  have hsumA : ∑ i, ⟪T (b i : E), T (b i : E)⟫_𝕜 =
      LinearMap.trace 𝕜 U (A.adjoint * A) := by
    rw [LinearMap.trace_eq_sum_inner (A.adjoint * A) b]
    apply Finset.sum_congr rfl
    intro i _
    change ⟪T (b i : E), T (b i : E)⟫_𝕜 = ⟪b i, A.adjoint (A (b i))⟫_𝕜
    rw [LinearMap.adjoint_inner_right, Submodule.coe_inner]
    rfl
  have hsumB : ∑ i, ⟪((B (b i) : U) : E), ((B (b i) : U) : E)⟫_𝕜 =
      LinearMap.trace 𝕜 U (A * A.adjoint) := by
    rw [LinearMap.trace_eq_sum_inner (A * A.adjoint) b]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Submodule.coe_inner U (B (b i)) (B (b i))]
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hB]
    exact LinearMap.adjoint_inner_left A (A.adjoint (b i)) (b i)
  have htrace : LinearMap.trace 𝕜 U (A.adjoint * A) =
      LinearMap.trace 𝕜 U (A * A.adjoint) :=
    LinearMap.trace_mul_comm 𝕜 A.adjoint A
  have hsumK : ∑ i, ⟪w i, w i⟫_𝕜 = 0 := by
    calc
      ∑ i, ⟪w i, w i⟫_𝕜 =
          ∑ i, (⟪T (b i : E), T (b i : E)⟫_𝕜 -
            ⟪((B (b i) : U) : E), ((B (b i) : U) : E)⟫_𝕜) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hterm i
      _ = (∑ i, ⟪T (b i : E), T (b i : E)⟫_𝕜) -
            (∑ i, ⟪((B (b i) : U) : E), ((B (b i) : U) : E)⟫_𝕜) := by
        rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [hsumA, hsumB, htrace, sub_self]
  have hsum_re : ∑ i, ‖w i‖ ^ 2 = 0 := by
    have h := congrArg (fun z : 𝕜 => RCLike.re z) hsumK
    rw [map_sum] at h
    have h' : ∑ i, RCLike.re (⟪w i, w i⟫_𝕜) = 0 := by
      simpa [RCLike.zero_re] using h
    simpa [inner_self_eq_norm_sq] using h'
  have hwzero : ∀ i, w i = 0 := by
    intro i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (Module.finrank 𝕜 U))), 0 ≤ ‖w j‖ ^ 2 :=
      fun j _ => by positivity
    have hzero : ‖w i‖ ^ 2 = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_re
      exact this i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hTinU : ∀ x : U, T.adjoint (x : E) ∈ U := by
    intro x
    have hrepr := b.sum_repr x
    have hx : T.adjoint (x : E) =
        ∑ i, (b.repr x).ofLp i • T.adjoint (b i : E) := by
      calc
        T.adjoint (x : E) = T.adjoint (∑ i, (b.repr x).ofLp i • (b i : U) : U) := by
          rw [hrepr]
        _ = ∑ i, (b.repr x).ofLp i • T.adjoint (b i : E) := by
          simp [map_sum, map_smul]
    rw [hx]
    apply U.sum_mem
    intro i _
    have hbi : T.adjoint (b i : E) ∈ U := by
      have hdec_i := hdec i
      rw [hwzero i, add_zero] at hdec_i
      rw [hdec_i]
      exact (B (b i)).2
    exact U.smul_mem ((b.repr x).ofLp i) hbi
  have hmem : U ∈ Module.End.invtSubmodule T.adjoint := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    exact hTinU ⟨x, hx⟩
  rw [Module.End.mem_invtSubmodule_adjoint_iff] at hmem
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at hmem
  exact hmem

end

end awesome_exams.ma103.final.y2021_fall.p3
