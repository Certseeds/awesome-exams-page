module

public import awesome_exams.ma117.final.y2020_fall.p2_5.statement

import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p2_5

open Filter
open scoped Topology

public section

private lemma hasDerivAt_N (f : ℝ → ℝ) (a b x : ℝ) (hfx : DifferentiableAt ℝ f x) :
    HasDerivAt (fun z : ℝ => f z - (f a + b * (z - a))) (deriv f x - b) x := by
  have hid : HasDerivAt (fun z : ℝ => z - a) 1 x := by
    simpa using (hasDerivAt_id x).sub_const a
  have hlin1 : HasDerivAt (fun z : ℝ => b * (z - a)) (b * 1) x := by
    simpa using hid.const_mul b
  have hconst : HasDerivAt (fun _ : ℝ => f a) 0 x :=
    hasDerivAt_const (x := x) (c := f a)
  have hlin : HasDerivAt (fun z : ℝ => f a + b * (z - a)) (0 + b * 1) x :=
    hconst.fun_add hlin1
  have h := hfx.hasDerivAt.fun_sub hlin
  convert h using 1
  ring

private lemma hasDerivAt_D (f : ℝ → ℝ) (a b x : ℝ) (hfx : DifferentiableAt ℝ f x) :
    HasDerivAt (fun z : ℝ => b * (z - a) * (f z - f a))
      (b * (f x - f a) + b * (x - a) * deriv f x) x := by
  have hid : HasDerivAt (fun z : ℝ => z - a) 1 x := by
    simpa using (hasDerivAt_id x).sub_const a
  have hlin : HasDerivAt (fun z : ℝ => b * (z - a)) (b * 1) x := by
    simpa using hid.const_mul b
  have hE : HasDerivAt (fun z : ℝ => f z - f a) (deriv f x) x := by
    exact hfx.hasDerivAt.sub_const (f a)
  have h := hlin.fun_mul hE
  convert h using 1
  ring

theorem p2_5 : p2_5_stmt := by
  intro f a htwice hb
  rcases htwice with ⟨hfevent, hdfa⟩
  set b : ℝ := deriv f a with hbdef
  set d : ℝ := deriv (deriv f) a with hddef
  have hfa_diff : DifferentiableAt ℝ f a := hfevent.self_of_nhds
  have hb0 : b ≠ 0 := by
    rw [hbdef]
    exact hb
  let N : ℝ → ℝ := fun z => f z - (f a + b * (z - a))
  let D : ℝ → ℝ := fun z => b * (z - a) * (f z - f a)
  have hNderiv : ∀ᶠ x in 𝓝[≠] a, HasDerivAt N (deriv f x - b) x := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hfevent] with x hx
    exact hasDerivAt_N f a b x hx
  have hDderiv : ∀ᶠ x in 𝓝[≠] a,
      HasDerivAt D (b * (f x - f a) + b * (x - a) * deriv f x) x := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hfevent] with x hx
    exact hasDerivAt_D f a b x hx
  -- Slopes at `a`.
  have hR2 : Tendsto (fun x : ℝ => (f x - f a) / (x - a)) (𝓝[≠] a) (𝓝 b) := by
    have h := hfa_diff.hasDerivAt.tendsto_slope
    have hfun : slope f a = fun x : ℝ => (f x - f a) / (x - a) := by
      funext x
      rw [slope_def_field]
    rw [hfun] at h
    have hb' : deriv f a = b := hbdef.symm
    simpa [hb'] using h
  have hR1 : Tendsto (fun x : ℝ => (deriv f x - b) / (x - a)) (𝓝[≠] a) (𝓝 d) := by
    have h := hdfa.hasDerivAt.tendsto_slope
    have hfun : slope (deriv f) a = fun x : ℝ => (deriv f x - deriv f a) / (x - a) := by
      funext x
      rw [slope_def_field]
    rw [hfun] at h
    have hb' : deriv f a = b := hbdef.symm
    have hd' : deriv (deriv f) a = d := hddef.symm
    simpa [hb', hd'] using h
  have hderivf_cont : Tendsto (deriv f) (𝓝[≠] a) (𝓝 b) := by
    have h := hdfa.continuousAt.tendsto
    have hb' : deriv f a = b := hbdef.symm
    have h2 : Tendsto (deriv f) (𝓝 a) (𝓝 b) := by simpa [hb'] using h
    exact h2.mono_left nhdsWithin_le_nhds
  have hBracket : Tendsto (fun x : ℝ => (f x - f a) / (x - a) + deriv f x)
      (𝓝[≠] a) (𝓝 (2 * b)) := by
    have h := hR2.add hderivf_cont
    rwa [show b + b = 2 * b by ring] at h
  have hDenLim : Tendsto (fun x : ℝ => b * ((f x - f a) / (x - a) + deriv f x))
      (𝓝[≠] a) (𝓝 (2 * b ^ 2)) := by
    have h := (tendsto_const_nhds (x := b)).mul hBracket
    rwa [show b * (2 * b) = 2 * b ^ 2 by ring] at h
  have hlim_ne : (2 * b ^ 2) ≠ 0 := by
    have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
    exact mul_ne_zero two_ne_zero hb2
  have hden_ne : ∀ᶠ x in 𝓝[≠] a,
      b * ((f x - f a) / (x - a) + deriv f x) ≠ 0 :=
    hDenLim.eventually_ne hlim_ne
  -- Ratio limit of derivatives.
  have hdiv_lim : Tendsto
      (fun x : ℝ => ((deriv f x - b) / (x - a)) /
        (b * ((f x - f a) / (x - a) + deriv f x)))
      (𝓝[≠] a) (𝓝 (d / (2 * b ^ 2))) := by
    have h := hR1.div hDenLim hlim_ne
    convert h using 1
  have hratio_eq : (fun x : ℝ => ((deriv f x - b) / (x - a)) /
        (b * ((f x - f a) / (x - a) + deriv f x))) =ᶠ[𝓝[≠] a]
      (fun x : ℝ => deriv N x / deriv D x) := by
    filter_upwards [hNderiv, hDderiv, self_mem_nhdsWithin] with x hN hD hxne
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr hxne
    rw [hN.deriv, hD.deriv]
    field_simp [hxa]
  have hdiv : Tendsto (fun x : ℝ => deriv N x / deriv D x)
      (𝓝[≠] a) (𝓝 (d / (2 * b ^ 2))) :=
    Tendsto.congr' hratio_eq hdiv_lim
  have hg' : ∀ᶠ x in 𝓝[≠] a, deriv D x ≠ 0 := by
    filter_upwards [hDderiv, hden_ne, self_mem_nhdsWithin] with x hD hbr hxne
    rw [hD.deriv]
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr hxne
    have hprod : b * (x - a) ≠ 0 := mul_ne_zero hb0 hxa
    have heq : b * (f x - f a) + b * (x - a) * deriv f x =
        (b * (x - a)) * ((f x - f a) / (x - a) + deriv f x) := by
      field_simp [hxa]
    rw [heq]
    exact mul_ne_zero hprod (right_ne_zero_of_mul hbr)
  have hNlim : Tendsto N (𝓝[≠] a) (𝓝 0) := by
    have hN_at : HasDerivAt N 0 a := by
      refine (hasDerivAt_N f a b a hfa_diff).congr_deriv ?_
      rw [hbdef]
      ring
    have hval : N a = 0 := by
      dsimp [N]
      ring
    have hcont : Tendsto N (𝓝 a) (𝓝 0) := by
      have h := hN_at.continuousAt.tendsto
      simpa [hval] using h
    exact hcont.mono_left nhdsWithin_le_nhds
  have hDlim : Tendsto D (𝓝[≠] a) (𝓝 0) := by
    have hD_at : HasDerivAt D 0 a := by
      refine (hasDerivAt_D f a b a hfa_diff).congr_deriv ?_
      ring
    have hval : D a = 0 := by
      dsimp [D]
      ring
    have hcont : Tendsto D (𝓝 a) (𝓝 0) := by
      have h := hD_at.continuousAt.tendsto
      simpa [hval] using h
    exact hcont.mono_left nhdsWithin_le_nhds
  have hlhop : Tendsto (fun x : ℝ => N x / D x) (𝓝[≠] a) (𝓝 (d / (2 * b ^ 2))) := by
    refine deriv.lhopital_zero_nhdsNE (f := N) (g := D) (a := a)
      (l := 𝓝 (d / (2 * b ^ 2))) ?_ ?_ ?_ ?_ ?_
    · filter_upwards [hNderiv] with x hx
      exact hx.differentiableAt
    · exact hg'
    · exact hNlim
    · exact hDlim
    · exact hdiv
  have hEneq : ∀ᶠ x in 𝓝[≠] a, f x - f a ≠ 0 := by
    have h := hR2.eventually_ne hb0
    filter_upwards [h, self_mem_nhdsWithin] with x hsl hxne hzero
    apply hsl
    rw [hzero, zero_div]
  have heq_target : (fun x : ℝ => N x / D x) =ᶠ[𝓝[≠] a]
      (fun x : ℝ => 1 / (deriv f a * (x - a)) - 1 / (f x - f a)) := by
    filter_upwards [hEneq, self_mem_nhdsWithin] with x hE hxne
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr hxne
    have hb' : deriv f a = b := hbdef.symm
    dsimp [N, D]
    rw [hb']
    field_simp [hxa, hE, hb0]
    ring
  have hfinal : Tendsto
      (fun x : ℝ => 1 / (deriv f a * (x - a)) - 1 / (f x - f a))
      (𝓝[≠] a) (𝓝 (d / (2 * b ^ 2))) :=
    Tendsto.congr' heq_target hlhop
  change Tendsto
      (fun x : ℝ => 1 / (deriv f a * (x - a)) - 1 / (f x - f a))
      (𝓝[≠] a) (𝓝 (deriv (deriv f) a / (2 * (deriv f a) ^ 2)))
  have hb' : deriv f a = b := hbdef.symm
  have hd' : deriv (deriv f) a = d := hddef.symm
  simpa [hb', hd'] using hfinal

end

end awesome_exams.ma117.final.y2020_fall.p2_5
