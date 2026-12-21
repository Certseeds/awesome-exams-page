module

public import awesome_exams.ma127.final.y2025_spring.p2_4.statement
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p2_4

open Filter
open scoped Topology

public section

private noncomputable def N24 (x : ℝ) : ℝ :=
  Real.exp (-x - x ^ 2 / 2) - 1 + 2 * x - Real.sin x

private noncomputable def N24_1 (x : ℝ) : ℝ :=
  -(1 + x) * Real.exp (-x - x ^ 2 / 2) + 2 - Real.cos x

private noncomputable def N24_2 (x : ℝ) : ℝ :=
  (x ^ 2 + 2 * x) * Real.exp (-x - x ^ 2 / 2) + Real.sin x

private noncomputable def N24_3 (x : ℝ) : ℝ :=
  (2 + 2 * x - (x ^ 2 + 2 * x) * (x + 1)) * Real.exp (-x - x ^ 2 / 2) + Real.cos x

private lemma deriv_arg (x : ℝ) :
    HasDerivAt (fun t : ℝ => -t - t ^ 2 / 2) (-1 - x) x := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := by
    simpa using hid.fun_neg
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 * x) / 2) x := by
    have h := (hasDerivAt_pow 2 x).div_const 2
    simpa using h
  have h := hneg.fun_sub hsq
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_E (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t - t ^ 2 / 2))
      ((-1 - x) * Real.exp (-x - x ^ 2 / 2)) x := by
  have h := (deriv_arg x).exp
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_N (x : ℝ) : HasDerivAt N24 (N24_1 x) x := by
  unfold N24
  have hE := hasDerivAt_E x
  have h2x : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    have h := (hasDerivAt_id x).const_mul 2
    simpa using h
  have hsin : HasDerivAt (fun t : ℝ => Real.sin t) (Real.cos x) x := Real.hasDerivAt_sin x
  have h := ((hE.sub_const 1).fun_add h2x).fun_sub hsin
  exact h.congr_deriv (by unfold N24_1; ring)

private lemma hasDerivAt_N1 (x : ℝ) : HasDerivAt N24_1 (N24_2 x) x := by
  unfold N24_1
  have hE := hasDerivAt_E x
  have h1x : HasDerivAt (fun t : ℝ => -(1 + t)) (-1) x := by
    have h := (hasDerivAt_id x).const_add 1
    simpa using h.fun_neg
  have hprod := h1x.fun_mul hE
  have hcos : HasDerivAt (fun t : ℝ => Real.cos t) (-Real.sin x) x := Real.hasDerivAt_cos x
  have h2 : HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 x := hasDerivAt_const x 2
  have h := (hprod.fun_add h2).fun_sub hcos
  exact h.congr_deriv (by unfold N24_2; ring)

private lemma hasDerivAt_N2 (x : ℝ) : HasDerivAt N24_2 (N24_3 x) x := by
  unfold N24_2
  have hE := hasDerivAt_E x
  have hq : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * t) (2 * x + 2) x := by
    have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using hid.const_mul 2
    have h := h2.fun_add hlin
    exact h.congr_deriv (by ring)
  have hprod := hq.fun_mul hE
  have hsin : HasDerivAt (fun t : ℝ => Real.sin t) (Real.cos x) x := Real.hasDerivAt_sin x
  have h := hprod.fun_add hsin
  exact h.congr_deriv (by unfold N24_3; ring)

private lemma cont_N1 : Continuous N24_1 := by
  unfold N24_1
  fun_prop

private lemma cont_N2 : Continuous N24_2 := by
  unfold N24_2
  fun_prop

private lemma cont_N3 : Continuous N24_3 := by
  unfold N24_3
  fun_prop

private lemma N1_zero : N24_1 0 = 0 := by
  unfold N24_1
  simp [Real.exp_zero]
  ring

private lemma N2_zero : N24_2 0 = 0 := by
  unfold N24_2
  simp

private lemma N3_zero : N24_3 0 = 3 := by
  unfold N24_3
  simp [Real.exp_zero]
  norm_num

private lemma tendsto_zero_of_cont {f : ℝ → ℝ} (hc : Continuous f) (h0 : f 0 = 0) :
    Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto f (𝓝 (0 : ℝ)) (𝓝 (f 0)) := hc.tendsto 0
  rw [h0] at h
  exact h.mono_left nhdsWithin_le_nhds

private lemma layer3 :
    Tendsto (fun x : ℝ => N24_2 x / (6 * x)) (𝓝[≠] (0 : ℝ)) (𝓝 ((1 : ℝ) / 2)) := by
  have hN3 : Tendsto (fun x : ℝ => N24_3 x / 6) (𝓝[≠] (0 : ℝ)) (𝓝 ((3 : ℝ) / 6)) := by
    have h := (cont_N3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    rw [N3_zero] at h
    exact h.div_const 6
  have hval : (3 : ℝ) / 6 = 1 / 2 := by norm_num
  rw [hval] at hN3
  refine HasDerivAt.lhopital_zero_nhdsNE (f := N24_2) (f' := N24_3)
    (g := fun x : ℝ => 6 * x) (g' := fun _ : ℝ => (6 : ℝ)) (a := 0) (l := 𝓝 ((1 : ℝ) / 2))
    (Eventually.of_forall fun x => hasDerivAt_N2 x) ?_ ?_ ?_ ?_ hN3
  · exact Eventually.of_forall fun x => by
      have h : HasDerivAt (fun t : ℝ => 6 * t) (6 * 1) x :=
        (hasDerivAt_id x).const_mul 6
      simpa using h
  · exact Eventually.of_forall fun _ => by norm_num
  · exact tendsto_zero_of_cont cont_N2 N2_zero
  · have hc : Continuous fun x : ℝ => 6 * x := by fun_prop
    have h : Tendsto (fun x : ℝ => 6 * x) (𝓝 (0 : ℝ)) (𝓝 (6 * 0)) := hc.tendsto 0
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds

private lemma layer2 :
    Tendsto (fun x : ℝ => N24_1 x / (3 * x ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 ((1 : ℝ) / 2)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE (f := N24_1) (f' := N24_2)
    (g := fun x : ℝ => 3 * x ^ 2) (g' := fun x : ℝ => 6 * x) (a := 0)
    (l := 𝓝 ((1 : ℝ) / 2))
    (Eventually.of_forall fun x => hasDerivAt_N1 x) ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => by
      have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h3 : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (3 * (2 * x)) x :=
        (h2.const_mul 3)
      convert h3 using 1
      ring
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    exact mul_ne_zero (by norm_num) hx
  · exact tendsto_zero_of_cont cont_N1 N1_zero
  · have hc : Continuous fun x : ℝ => 3 * x ^ 2 := by fun_prop
    have h : Tendsto (fun x : ℝ => 3 * x ^ 2) (𝓝 (0 : ℝ)) (𝓝 (3 * (0 : ℝ) ^ 2)) := hc.tendsto 0
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds
  · exact layer3

private lemma layer1 :
    Tendsto (fun x : ℝ => N24 x / x ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 ((1 : ℝ) / 2)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE (f := N24) (f' := N24_1)
    (g := fun x : ℝ => x ^ 3) (g' := fun x : ℝ => 3 * x ^ 2) (a := 0)
    (l := 𝓝 ((1 : ℝ) / 2))
    (Eventually.of_forall fun x => hasDerivAt_N x) ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => by
      simpa using hasDerivAt_pow 3 x
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    exact mul_ne_zero (by norm_num) hx2
  · have hc : Continuous N24 := by
      unfold N24
      fun_prop
    have h0 : N24 0 = 0 := by
      unfold N24
      simp [Real.exp_zero]
    exact tendsto_zero_of_cont hc h0
  · have hc : Continuous fun x : ℝ => x ^ 3 := by fun_prop
    have h : Tendsto (fun x : ℝ => x ^ 3) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 3)) := hc.tendsto 0
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds
  · exact layer2

theorem p2_4 : p2_4_stmt := by
  unfold p2_4_stmt f24
  convert layer1 using 1
  ext x
  rfl

end

end awesome_exams.ma127.final.y2025_spring.p2_4
