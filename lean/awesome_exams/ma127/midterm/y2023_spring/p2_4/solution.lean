module

public import awesome_exams.ma127.midterm.y2023_spring.p2_4.statement
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p2_4

open Filter
open scoped Topology

@[expose] public section

private noncomputable def F0 (x : ℝ) : ℝ := 3 * Real.sin (2 * x) - 2 * Real.sin (3 * x)
private noncomputable def G0 (x : ℝ) : ℝ := 6 * x ^ 3 + x ^ 4
private noncomputable def F1 (x : ℝ) : ℝ := 6 * Real.cos (2 * x) - 6 * Real.cos (3 * x)
private noncomputable def G1 (x : ℝ) : ℝ := 18 * x ^ 2 + 4 * x ^ 3
private noncomputable def F2 (x : ℝ) : ℝ := -12 * Real.sin (2 * x) + 18 * Real.sin (3 * x)
private noncomputable def G2 (x : ℝ) : ℝ := 36 * x + 12 * x ^ 2
private noncomputable def F3 (x : ℝ) : ℝ := -24 * Real.cos (2 * x) + 54 * Real.cos (3 * x)
private noncomputable def G3 (x : ℝ) : ℝ := 36 + 24 * x

private lemma hasDerivAt_sin_lin (a c : ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => c * Real.sin (a * y)) (c * (Real.cos (a * x) * a)) x := by
  simpa [Function.comp_def, mul_one] using
    ((Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)).const_mul c

private lemma hasDerivAt_cos_lin (a c : ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => c * Real.cos (a * y)) (c * (-Real.sin (a * x) * a)) x := by
  simpa [Function.comp_def, mul_one] using
    ((Real.hasDerivAt_cos (a * x)).comp x ((hasDerivAt_id x).const_mul a)).const_mul c

private lemma hasDerivAt_F0 (x : ℝ) : HasDerivAt F0 (F1 x) x := by
  have h := (hasDerivAt_sin_lin 2 3 x).sub (hasDerivAt_sin_lin 3 2 x)
  have hfun : ((fun y : ℝ => 3 * Real.sin (2 * y)) -
      fun y : ℝ => 2 * Real.sin (3 * y)) = F0 := by
    funext y
    simp [F0, Pi.sub_apply]
  rw [hfun] at h
  convert h using 1
  simp [F1]
  ring

private lemma hasDerivAt_G0 (x : ℝ) : HasDerivAt G0 (G1 x) x := by
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * x ^ 3) x := by
    simpa using hasDerivAt_pow 4 x
  have h := (h3.const_mul 6).add h4
  have hfun : ((fun y : ℝ => 6 * y ^ 3) + fun y : ℝ => y ^ 4) = G0 := by
    funext y
    simp [G0, Pi.add_apply]
  rw [hfun] at h
  convert h using 1
  simp [G1]
  ring

private lemma hasDerivAt_F1 (x : ℝ) : HasDerivAt F1 (F2 x) x := by
  have h := (hasDerivAt_cos_lin 2 6 x).sub (hasDerivAt_cos_lin 3 6 x)
  have hfun : ((fun y : ℝ => 6 * Real.cos (2 * y)) -
      fun y : ℝ => 6 * Real.cos (3 * y)) = F1 := by
    funext y
    simp [F1, Pi.sub_apply]
  rw [hfun] at h
  convert h using 1
  simp [F2]
  ring

private lemma hasDerivAt_G1 (x : ℝ) : HasDerivAt G1 (G2 x) x := by
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h := (h2.const_mul 18).add (h3.const_mul 4)
  have hfun : ((fun y : ℝ => 18 * y ^ 2) + fun y : ℝ => 4 * y ^ 3) = G1 := by
    funext y
    simp [G1, Pi.add_apply]
  rw [hfun] at h
  convert h using 1
  simp [G2]
  ring

private lemma hasDerivAt_F2 (x : ℝ) : HasDerivAt F2 (F3 x) x := by
  have h := (hasDerivAt_sin_lin 2 (-12) x).add (hasDerivAt_sin_lin 3 18 x)
  have hfun : ((fun y : ℝ => -12 * Real.sin (2 * y)) +
      fun y : ℝ => 18 * Real.sin (3 * y)) = F2 := by
    funext y
    simp [F2, Pi.add_apply]
  rw [hfun] at h
  convert h using 1
  simp [F3]
  ring

private lemma hasDerivAt_G2 (x : ℝ) : HasDerivAt G2 (G3 x) x := by
  have h1 : HasDerivAt (fun x : ℝ => x) (1 : ℝ) x := hasDerivAt_id x
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h := (h1.const_mul 36).add (h2.const_mul 12)
  have hfun : ((fun y : ℝ => 36 * y) + fun y : ℝ => 12 * y ^ 2) = G2 := by
    funext y
    simp [G2, Pi.add_apply]
  rw [hfun] at h
  convert h using 1
  simp [G3]
  ring

private lemma near_abs_lt_one :
    ∀ᶠ x in 𝓝[≠] (0 : ℝ), |x| < 1 := by
  have h : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hx
  exact h.filter_mono nhdsWithin_le_nhds

private lemma G1_ne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), G1 x ≠ 0 := by
  filter_upwards [near_abs_lt_one, self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ)] with x hx hx0
  have hxabs : -1 < x ∧ x < 1 := abs_lt.mp hx
  have hxne : x ≠ 0 := hx0
  have hfac : G1 x = x ^ 2 * (18 + 4 * x) := by simp [G1]; ring
  rw [hfac]
  refine mul_ne_zero (pow_ne_zero 2 hxne) ?_
  nlinarith [hxabs.1, hxabs.2]

private lemma G2_ne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), G2 x ≠ 0 := by
  filter_upwards [near_abs_lt_one, self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ)] with x hx hx0
  have hxabs : -1 < x ∧ x < 1 := abs_lt.mp hx
  have hxne : x ≠ 0 := hx0
  have hfac : G2 x = 12 * x * (3 + x) := by simp [G2]; ring
  rw [hfac]
  refine mul_ne_zero (mul_ne_zero (by norm_num) hxne) ?_
  nlinarith [hxabs.1, hxabs.2]

private lemma G3_ne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), G3 x ≠ 0 := by
  filter_upwards [near_abs_lt_one] with x hx
  have hxabs : -1 < x ∧ x < 1 := abs_lt.mp hx
  simp only [G3]
  nlinarith [hxabs.1, hxabs.2]

private lemma continuous_tendsto_zero (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 = 0) :
    Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have h := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  simpa [h0] using h

private lemma F0_tendsto_zero : Tendsto F0 (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
  continuous_tendsto_zero F0 (by unfold F0; fun_prop) (by simp [F0])

private lemma G0_tendsto_zero : Tendsto G0 (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
  continuous_tendsto_zero G0 (by unfold G0; fun_prop) (by simp [G0])

private lemma F1_tendsto_zero : Tendsto F1 (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
  continuous_tendsto_zero F1 (by unfold F1; fun_prop) (by simp [F1])

private lemma G1_tendsto_zero : Tendsto G1 (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
  continuous_tendsto_zero G1 (by unfold G1; fun_prop) (by simp [G1])

private lemma F2_tendsto_zero : Tendsto F2 (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
  continuous_tendsto_zero F2 (by unfold F2; fun_prop) (by simp [F2])

private lemma G2_tendsto_zero : Tendsto G2 (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
  continuous_tendsto_zero G2 (by unfold G2; fun_prop) (by simp [G2])

theorem p2_4 : p2_4_stmt := by
  unfold p2_4_stmt
  change Tendsto (fun x : ℝ => F0 x / G0 x) (𝓝[≠] (0 : ℝ)) (𝓝 (5 / 6))
  have hlim3 : Tendsto (fun x : ℝ => F3 x / G3 x) (𝓝[≠] (0 : ℝ)) (𝓝 (5 / 6)) := by
    have hcontF : ContinuousAt F3 0 := by unfold F3; fun_prop
    have hcontG : ContinuousAt G3 0 := by unfold G3; fun_prop
    have hdiv : ContinuousAt (fun x : ℝ => F3 x / G3 x) 0 :=
      hcontF.div hcontG (by simp [G3])
    have h := (hdiv.tendsto).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    have hval : F3 0 / G3 0 = (5 : ℝ) / 6 := by simp [F3, G3]; norm_num
    simpa [hval] using h
  have hlim2 : Tendsto (fun x : ℝ => F2 x / G2 x) (𝓝[≠] (0 : ℝ)) (𝓝 (5 / 6)) :=
    HasDerivAt.lhopital_zero_nhdsNE (a := (0 : ℝ)) (l := 𝓝 (5 / 6))
      (f := F2) (f' := F3) (g := G2) (g' := G3)
      (Eventually.of_forall hasDerivAt_F2)
      (Eventually.of_forall hasDerivAt_G2)
      G3_ne F2_tendsto_zero G2_tendsto_zero hlim3
  have hlim1 : Tendsto (fun x : ℝ => F1 x / G1 x) (𝓝[≠] (0 : ℝ)) (𝓝 (5 / 6)) :=
    HasDerivAt.lhopital_zero_nhdsNE (a := (0 : ℝ)) (l := 𝓝 (5 / 6))
      (f := F1) (f' := F2) (g := G1) (g' := G2)
      (Eventually.of_forall hasDerivAt_F1)
      (Eventually.of_forall hasDerivAt_G1)
      G2_ne F1_tendsto_zero G1_tendsto_zero hlim2
  exact HasDerivAt.lhopital_zero_nhdsNE (a := (0 : ℝ)) (l := 𝓝 (5 / 6))
    (f := F0) (f' := F1) (g := G0) (g' := G1)
    (Eventually.of_forall hasDerivAt_F0)
    (Eventually.of_forall hasDerivAt_G0)
    G1_ne F0_tendsto_zero G0_tendsto_zero hlim1

end

end awesome_exams.ma127.midterm.y2023_spring.p2_4
