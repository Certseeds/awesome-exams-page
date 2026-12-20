module

public import awesome_exams.ma117.final.y2015_fall.p2_2.statement

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p2_2

open Filter
open scoped Topology

public section

private lemma tendsto_log_one_add_div :
    Tendsto (fun t : ℝ => Real.log (1 + t) / t) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  have hlog : HasDerivAt Real.log ((1 + 0 : ℝ)⁻¹) (1 + 0) :=
    Real.hasDerivAt_log (by norm_num)
  have hd : HasDerivAt (fun u : ℝ => Real.log (1 + u)) 1 0 := by
    have h := hlog.comp 0 h1
    convert h using 1
    · funext u; rfl
    · norm_num
  have hts := hd.tendsto_slope_zero
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm, Real.log_one] using hts

theorem p2_2 : p2_2_stmt := by
  have hsmall0 : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsmall : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
      x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Filter.eventually_iff.mpr hsmall0)
  have hne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using hx
  have hA : Tendsto (fun x : ℝ => Real.log (Real.cos x) / (Real.cos x - 1))
      (𝓝[≠] 0) (𝓝 1) := by
    let u : ℝ → ℝ := fun x => Real.cos x - 1
    have hu_tendsto : Tendsto u (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun x : ℝ => Real.cos x - 1) 0 :=
        (Real.continuous_cos.continuousAt (x := 0)).sub continuousAt_const
      have h2 : Tendsto (fun x : ℝ => Real.cos x - 1) (𝓝[≠] (0 : ℝ))
          (𝓝 (Real.cos 0 - 1)) :=
        hcont.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {0}ᶜ))
      simpa [u, Real.cos_zero] using h2
    have hu_ne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), u x ≠ 0 := by
      filter_upwards [hsmall, hne] with x hxsmall hxne hux
      have hx1 : -(2 * Real.pi) < x := by linarith [hxsmall.1, Real.pi_pos]
      have hx2 : x < 2 * Real.pi := by linarith [hxsmall.2, Real.pi_pos]
      have hcos1 : Real.cos x = 1 := by
        have : Real.cos x - 1 = 0 := hux
        linarith
      exact hxne ((Real.cos_eq_one_iff_of_lt_of_lt hx1 hx2).mp hcos1)
    have hu : Tendsto u (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto (by
        filter_upwards [hu_ne] with x hx
        simpa using hx)
    have hraw := (tendsto_log_one_add_div).comp hu
    refine hraw.congr fun x => ?_
    dsimp [u]
    rw [show 1 + (Real.cos x - 1) = Real.cos x by ring]
  have hB : Tendsto (fun x : ℝ => (Real.cos x - 1) / Real.sin x ^ 2)
      (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
    have hBC : (fun x : ℝ => (Real.cos x - 1) / Real.sin x ^ 2) =ᶠ[𝓝[≠] 0]
        (fun x : ℝ => (-1 : ℝ) / (1 + Real.cos x)) := by
      filter_upwards [hsmall, hne] with x hxsmall hxne
      have hx1 : -Real.pi < x := by linarith [hxsmall.1, Real.pi_pos]
      have hx2 : x < Real.pi := by linarith [hxsmall.2, Real.pi_pos]
      have hsin_ne : Real.sin x ≠ 0 := by
        intro hs
        exact hxne ((Real.sin_eq_zero_iff_of_lt_of_lt hx1 hx2).mp hs)
      have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hxsmall
      have h1cos_ne : 1 + Real.cos x ≠ 0 := by linarith
      field_simp [hsin_ne, h1cos_ne]
      nlinarith [Real.sin_sq_add_cos_sq x]
    have hCcont : ContinuousAt (fun x : ℝ => (-1 : ℝ) / (1 + Real.cos x)) 0 := by
      have hden : ContinuousAt (fun x : ℝ => 1 + Real.cos x) 0 :=
        continuousAt_const.add Real.continuous_cos.continuousAt
      have hne0 : (1 : ℝ) + Real.cos 0 ≠ 0 := by norm_num [Real.cos_zero]
      exact continuousAt_const.div hden hne0
    have hC : Tendsto (fun x : ℝ => (-1 : ℝ) / (1 + Real.cos x))
        (𝓝[≠] 0) (𝓝 ((-1 : ℝ) / (1 + Real.cos 0))) :=
      hCcont.tendsto.mono_left nhdsWithin_le_nhds
    have hC' : Tendsto (fun x : ℝ => (-1 : ℝ) / (1 + Real.cos x))
        (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
      convert hC using 1
      norm_num [Real.cos_zero]
    exact Tendsto.congr' hBC.symm hC'
  have hcos2 : Tendsto (fun x : ℝ => Real.cos x ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ => Real.cos x ^ 2) 0 :=
      (Real.continuous_cos.continuousAt (x := 0)).pow 2
    have h : Tendsto (fun x : ℝ => Real.cos x ^ 2) (𝓝[≠] (0 : ℝ))
        (𝓝 (Real.cos 0 ^ 2)) :=
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {0}ᶜ))
    simpa [Real.cos_zero] using h
  have hprod : Tendsto
      (fun x : ℝ => (Real.cos x ^ 2 * (Real.log (Real.cos x) / (Real.cos x - 1))) *
        ((Real.cos x - 1) / Real.sin x ^ 2))
      (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
    have h1 := hcos2.mul hA
    have h2 := h1.mul hB
    simpa using h2
  have hprod_eq : (fun x : ℝ => Real.cot x ^ 2 * Real.log (Real.cos x)) =ᶠ[𝓝[≠] 0]
      (fun x : ℝ => (Real.cos x ^ 2 * (Real.log (Real.cos x) / (Real.cos x - 1))) *
        ((Real.cos x - 1) / Real.sin x ^ 2)) := by
    filter_upwards [hsmall, hne] with x hxsmall hxne
    have hx1 : -Real.pi < x := by linarith [hxsmall.1, Real.pi_pos]
    have hx2 : x < Real.pi := by linarith [hxsmall.2, Real.pi_pos]
    have hsin_ne : Real.sin x ≠ 0 := by
      intro hs
      exact hxne ((Real.sin_eq_zero_iff_of_lt_of_lt hx1 hx2).mp hs)
    have hx1' : -(2 * Real.pi) < x := by linarith [hxsmall.1, Real.pi_pos]
    have hx2' : x < 2 * Real.pi := by linarith [hxsmall.2, Real.pi_pos]
    have hcosm1_ne : Real.cos x - 1 ≠ 0 := by
      intro h
      exact hxne ((Real.cos_eq_one_iff_of_lt_of_lt hx1' hx2').mp (sub_eq_zero.mp h))
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hsin_ne, hcosm1_ne]
  have hlim_cot : Tendsto (fun x : ℝ => Real.cot x ^ 2 * Real.log (Real.cos x))
      (𝓝[≠] 0) (𝓝 (-1 / 2)) :=
    Tendsto.congr' hprod_eq.symm hprod
  have hlog_cot : Tendsto (fun x : ℝ => Real.log (Real.cos x) * Real.cot x ^ 2)
      (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
    refine hlim_cot.congr fun x => ?_
    ring
  have hexp_lim : Tendsto
      (fun x : ℝ => Real.exp (Real.log (Real.cos x) * Real.cot x ^ 2))
      (𝓝[≠] 0) (𝓝 (Real.exp (-1 / 2))) :=
    (Real.continuous_exp.tendsto (-1 / 2)).comp hlog_cot
  have hrpow_eq : (fun x : ℝ => Real.rpow (Real.cos x) (Real.cot x ^ 2)) =ᶠ[𝓝[≠] 0]
      (fun x : ℝ => Real.exp (Real.log (Real.cos x) * Real.cot x ^ 2)) := by
    filter_upwards [hsmall] with x hxsmall
    have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hxsmall
    change Real.cos x ^ (Real.cot x ^ 2) =
      Real.exp (Real.log (Real.cos x) * Real.cot x ^ 2)
    rw [Real.rpow_def_of_pos hcos_pos]
  exact Tendsto.congr' hrpow_eq.symm hexp_lim

end

end awesome_exams.ma117.final.y2015_fall.p2_2
