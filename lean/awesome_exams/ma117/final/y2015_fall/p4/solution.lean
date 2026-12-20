module

public import awesome_exams.ma117.final.y2015_fall.p4.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p4

open Filter
open scoped Topology

public section

private lemma tendsto_sin_mul_div (a : ℝ) :
    Tendsto (fun x : ℝ => Real.sin (a * x) / x) (𝓝[≠] 0) (𝓝 a) := by
  have hlin : HasDerivAt (fun x : ℝ => a * x) a 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_mul a
    convert h using 1
    · funext y; rfl
    · ring
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (a * x)) a 0 := by
    have hcomp := (Real.hasDerivAt_sin (a * 0)).comp 0 hlin
    convert hcomp using 1
    · funext x; rfl
    · simp [Real.cos_zero]
  have hslope := hsin.tendsto_slope_zero
  refine hslope.congr fun x => ?_
  rw [show a * (0 + x) = a * x by ring, show a * 0 = 0 by ring, Real.sin_zero,
    sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma tendsto_sin_half_div :
    Tendsto (fun x : ℝ => Real.sin (x / 2) / x) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hmap : Tendsto (fun x : ℝ => x / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    have hcont : ContinuousAt (fun x : ℝ => x / 2) 0 := continuousAt_id.div_const 2
    have ht : Tendsto (fun x : ℝ => x / 2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 / 2)) :=
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {0}ᶜ))
    have ht0 : Tendsto (fun x : ℝ => x / 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      convert ht using 1
      norm_num
    have hne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x / 2 ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxne : x ≠ 0 := by simpa using hx
      exact div_ne_zero hxne (by norm_num)
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0 (by
      filter_upwards [hne] with x hx
      simpa using hx)
  have hcomp := Real.tendsto_sin_div_nhdsNE_zero.comp hmap
  have hmul := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hcomp
  have hmul' : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * (Real.sin (x / 2) / (x / 2)))
      (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have hlim : (1 / 2 : ℝ) * 1 = 1 / 2 := by norm_num
    rw [hlim] at hmul
    refine hmul.congr fun x => ?_
    simp [Function.comp_apply]
  have hEq : (fun x : ℝ => (1 / 2 : ℝ) * (Real.sin (x / 2) / (x / 2))) =ᶠ[𝓝[≠] 0]
      (fun x : ℝ => Real.sin (x / 2) / x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxne : x ≠ 0 := by simpa using hx
    field_simp [hxne]
  exact Tendsto.congr' hEq hmul'

private lemma tendsto_sin_ratio (a : ℝ) :
    Tendsto (fun x : ℝ => Real.sin (a * x) / Real.sin (x / 2))
      (𝓝[≠] 0) (𝓝 (2 * a)) := by
  have hsinax := tendsto_sin_mul_div a
  have hsinhalf := tendsto_sin_half_div
  have hsmall0 : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsmall : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ∈ Set.Ioo (-Real.pi) Real.pi :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Filter.eventually_iff.mpr hsmall0)
  have hne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using hx
  have hsinhalf_ne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), Real.sin (x / 2) ≠ 0 := by
    filter_upwards [hsmall, hne] with x hxsmall hxne
    have hxhalf1 : -Real.pi < x / 2 := by linarith [hxsmall.1, Real.pi_pos]
    have hxhalf2 : x / 2 < Real.pi := by linarith [hxsmall.2, Real.pi_pos]
    intro hs
    have hxhalf0 : x / 2 = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt hxhalf1 hxhalf2).mp hs
    apply hxne
    linarith
  have hhalf_inv := hsinhalf.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hprod := hsinax.mul hhalf_inv
  have hprod' : Tendsto
      (fun x : ℝ => (Real.sin (a * x) / x) * (Real.sin (x / 2) / x)⁻¹)
      (𝓝[≠] 0) (𝓝 (2 * a)) := by
    have hlim : a * (1 / 2 : ℝ)⁻¹ = 2 * a := by
      have hhalf_inv_val : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
      rw [hhalf_inv_val]
      ring
    rw [hlim] at hprod
    refine hprod.congr fun x => ?_
    rfl
  have hEq : (fun x : ℝ => (Real.sin (a * x) / x) * (Real.sin (x / 2) / x)⁻¹)
      =ᶠ[𝓝[≠] 0] (fun x : ℝ => Real.sin (a * x) / Real.sin (x / 2)) := by
    filter_upwards [hne, hsinhalf_ne] with x hxne hsin_ne
    field_simp [hxne, hsin_ne]
  exact Tendsto.congr' hEq hprod'

private lemma tendsto_f4_left (a b : ℝ) :
    Tendsto (f4 a b) (𝓝[<] 0) (𝓝 (-a * Real.sqrt 2)) := by
  let c : ℝ := -(1 / Real.sqrt 2)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hratio := (tendsto_sin_ratio a).mono_left (nhdsLT_le_nhdsNE (0 : ℝ))
  have hscaled : Tendsto
      (fun x : ℝ => c * (Real.sin (a * x) / Real.sin (x / 2)))
      (𝓝[<] 0) (𝓝 (c * (2 * a))) :=
    (tendsto_const_nhds (x := c)).mul hratio
  have hlimit_eq : c * (2 * a) = -a * Real.sqrt 2 := by
    dsimp [c]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hsqrt_ne]
    rw [hsq]
  have hscaled' : Tendsto
      (fun x : ℝ => c * (Real.sin (a * x) / Real.sin (x / 2)))
      (𝓝[<] 0) (𝓝 (-a * Real.sqrt 2)) := by
    rw [hlimit_eq] at hscaled
    exact hscaled
  have hsmall0 : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsmall : ∀ᶠ x in 𝓝[<] (0 : ℝ),
      x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Filter.eventually_iff.mpr hsmall0)
  have hEq : f4 a b =ᶠ[𝓝[<] (0 : ℝ)]
      (fun x : ℝ => c * (Real.sin (a * x) / Real.sin (x / 2))) := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with x hxsmall hxneg
    have hxneg' : x < 0 := by simpa using hxneg
    have hcos2 := Real.cos_two_mul_eq_one_sub (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hcos2
    have hdiff : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by linarith
    have hsinneg : Real.sin (x / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith)
        (by linarith [hxsmall.1, Real.pi_pos])
    have hsqrt_id : Real.sqrt (1 - Real.cos x) = -Real.sqrt 2 * Real.sin (x / 2) := by
      rw [hdiff, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq_eq_abs, abs_of_neg hsinneg]
      ring
    have hsin_ne : Real.sin (x / 2) ≠ 0 := ne_of_lt hsinneg
    dsimp [f4]
    rw [ite_eq_left hxneg', hsqrt_id]
    dsimp [c]
    field_simp [hsin_ne, hsqrt_ne]
  exact Tendsto.congr' hEq.symm hscaled'

private lemma tendsto_log_one_add_div_gt :
    Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[>] 0) (𝓝 1) := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  have hlog : HasDerivAt Real.log ((1 + 0 : ℝ)⁻¹) (1 + 0) :=
    Real.hasDerivAt_log (by norm_num)
  have hd : HasDerivAt (fun u : ℝ => Real.log (1 + u)) 1 0 := by
    have h := hlog.comp 0 h1
    convert h using 1
    · funext u; rfl
    · norm_num
  have hright := hd.tendsto_slope_zero_right
  refine hright.congr fun x => ?_
  rw [show 1 + (0 + x) = 1 + x by ring, show (1 : ℝ) + 0 = 1 by norm_num,
    Real.log_one, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma tendsto_f4_right (a b : ℝ) :
    Tendsto (f4 a b) (𝓝[>] 0) (𝓝 (-1)) := by
  have hlog := tendsto_log_one_add_div_gt
  have hneg : Tendsto (fun x : ℝ => -(Real.log (1 + x) / x)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using hlog.neg
  have hEq : f4 a b =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x : ℝ => -(Real.log (1 + x) / x)) := by
    filter_upwards [self_mem_nhdsWithin] with x hxpos
    have hxpos' : 0 < x := by simpa using hxpos
    have hxne : x ≠ 0 := ne_of_gt hxpos'
    have h1x_ne : 1 + x ≠ 0 := by linarith
    have hx2x : x ^ 2 + x = x * (1 + x) := by ring
    have hlogmul : Real.log (x ^ 2 + x) = Real.log x + Real.log (1 + x) := by
      rw [hx2x]
      exact Real.log_mul hxne h1x_ne
    dsimp [f4]
    rw [ite_eq_right (by linarith : ¬ x < 0), ite_eq_right (ne_of_gt hxpos')]
    rw [hlogmul]
    field_simp [hxne]
    ring
  exact Tendsto.congr' hEq.symm hneg

theorem p4 : p4_stmt := by
  intro a b
  constructor
  · intro hcont
    have hmem0 : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hcont0 : ContinuousAt (f4 a b) 0 := hcont.continuousAt hmem0
    have hleft_b : Tendsto (f4 a b) (𝓝[<] (0 : ℝ)) (𝓝 b) := by
      have h : Tendsto (f4 a b) (𝓝[<] (0 : ℝ)) (𝓝 (f4 a b 0)) :=
        hcont0.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Iio 0))
      simpa [f4] using h
    have hright_b : Tendsto (f4 a b) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
      have h : Tendsto (f4 a b) (𝓝[>] (0 : ℝ)) (𝓝 (f4 a b 0)) :=
        hcont0.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
      simpa [f4] using h
    have hb_left : b = -a * Real.sqrt 2 :=
      tendsto_nhds_unique hleft_b (tendsto_f4_left a b)
    have hb_right : b = -1 :=
      tendsto_nhds_unique hright_b (tendsto_f4_right a b)
    have hleft_eq : -a * Real.sqrt 2 = -1 := hb_left.symm.trans hb_right
    have hmul : a * Real.sqrt 2 = 1 := by linarith
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hright_val : (1 / Real.sqrt 2) * Real.sqrt 2 = 1 := by
      field_simp [hsqrt_ne]
    have ha : a = 1 / Real.sqrt 2 := by
      apply mul_right_cancel₀ hsqrt_ne
      rw [hmul, hright_val]
    exact ⟨ha, hb_right⟩
  · rintro ⟨ha, hb⟩
    subst a
    subst b
    intro x hx
    have hxI : x ∈ Set.Ioo (-Real.pi) Real.pi := hx
    by_cases hxneg : x < 0
    · have hcos_ne1 : Real.cos x ≠ 1 := by
        intro hc
        have hx1 : -(2 * Real.pi) < x := by linarith [hxI.1, Real.pi_pos]
        have hx2 : x < 2 * Real.pi := by linarith [hxI.2, Real.pi_pos]
        have hx0 : x = 0 := (Real.cos_eq_one_iff_of_lt_of_lt hx1 hx2).mp hc
        linarith
      have h1cos_pos : 0 < 1 - Real.cos x := by
        have hlt : Real.cos x < 1 := lt_of_le_of_ne (Real.cos_le_one x) hcos_ne1
        linarith
      have hden_ne : Real.sqrt (1 - Real.cos x) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr h1cos_pos)
      have hnum_cont : ContinuousAt
          (fun y : ℝ => Real.sin ((1 / Real.sqrt 2) * y)) x :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
      have hden_cont : ContinuousAt
          (fun y : ℝ => Real.sqrt (1 - Real.cos y)) x :=
        (Real.continuous_sqrt.comp (continuous_const.sub Real.continuous_cos)).continuousAt
      have hg_cont : ContinuousAt
          (fun y : ℝ => Real.sin ((1 / Real.sqrt 2) * y) / Real.sqrt (1 - Real.cos y)) x :=
        hnum_cont.div hden_cont hden_ne
      have hEq : f4 (1 / Real.sqrt 2) (-1) =ᶠ[𝓝 x]
          (fun y : ℝ => Real.sin ((1 / Real.sqrt 2) * y) / Real.sqrt (1 - Real.cos y)) := by
        filter_upwards [Iio_mem_nhds hxneg] with y hy
        have hyneg : y < 0 := by simpa using hy
        simp [f4, hyneg]
      exact (hg_cont.congr_of_eventuallyEq hEq).continuousWithinAt
    · by_cases hx0 : x = 0
      · subst x
        have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        have hsqrt_mul : (1 / Real.sqrt 2) * Real.sqrt 2 = 1 := by
          field_simp [hsqrt_ne]
        have hleft0 : Tendsto (f4 (1 / Real.sqrt 2) (-1)) (𝓝[<] (0 : ℝ))
            (𝓝 (-1)) := by
          have h := tendsto_f4_left (1 / Real.sqrt 2) (-1)
          convert h using 1
          rw [show -(1 / Real.sqrt 2) * Real.sqrt 2 =
            -((1 / Real.sqrt 2) * Real.sqrt 2) by ring, hsqrt_mul]
        have hright0 : Tendsto (f4 (1 / Real.sqrt 2) (-1)) (𝓝[>] (0 : ℝ))
            (𝓝 (-1)) := tendsto_f4_right (1 / Real.sqrt 2) (-1)
        have hf0 : f4 (1 / Real.sqrt 2) (-1) 0 = -1 := by simp [f4]
        have hleftC : ContinuousWithinAt (f4 (1 / Real.sqrt 2) (-1)) (Set.Iio 0) 0 := by
          rw [ContinuousWithinAt, hf0]
          exact hleft0
        have hrightC : ContinuousWithinAt (f4 (1 / Real.sqrt 2) (-1)) (Set.Ioi 0) 0 := by
          rw [ContinuousWithinAt, hf0]
          exact hright0
        exact (continuousAt_iff_continuous_left'_right'.mpr ⟨hleftC, hrightC⟩).continuousWithinAt
      · have hxpos : 0 < x := lt_of_le_of_ne (not_lt.mp hxneg) (Ne.symm hx0)
        have hx2x_ne : x ^ 2 + x ≠ 0 := by nlinarith [hxpos]
        have hnum_cont : ContinuousAt (fun y : ℝ => 1 / y) x :=
          continuousAt_const.div continuousAt_id hx0
        have hlog1 : ContinuousAt (fun y : ℝ => Real.log y) x :=
          Real.continuousAt_log hx0
        have hpoly_cont : ContinuousAt (fun y : ℝ => y ^ 2 + y) x :=
          ((continuous_id.pow 2).add continuous_id).continuousAt
        have hlog2 : ContinuousAt (fun y : ℝ => Real.log (y ^ 2 + y)) x :=
          hpoly_cont.log hx2x_ne
        have hg_cont : ContinuousAt
            (fun y : ℝ => (1 / y) * (Real.log y - Real.log (y ^ 2 + y))) x :=
          hnum_cont.mul (hlog1.sub hlog2)
        have hEq : f4 (1 / Real.sqrt 2) (-1) =ᶠ[𝓝 x]
            (fun y : ℝ => (1 / y) * (Real.log y - Real.log (y ^ 2 + y))) := by
          filter_upwards [Ioi_mem_nhds hxpos] with y hy
          have hypos : 0 < y := hy
          simp [f4, show ¬ y < 0 by linarith, show y ≠ 0 by linarith]
        exact (hg_cont.congr_of_eventuallyEq hEq).continuousWithinAt

end

end awesome_exams.ma117.final.y2015_fall.p4
