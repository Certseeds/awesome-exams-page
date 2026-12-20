module

public import awesome_exams.ma117.final.y2015_fall.p2_3.statement

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p2_3

open Filter
open scoped Topology

public section

private lemma tendsto_curve23_atBot : Tendsto curve23 atBot (𝓝 0) := by
  have hxexp : Tendsto (fun x : ℝ => x * Real.exp x) atBot (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop
    have hneg := h.neg
    rw [show (-0 : ℝ) = 0 by norm_num] at hneg
    refine hneg.congr fun x => ?_
    simp only [Function.comp_apply, neg_neg, pow_one]
    ring
  have hnum : Tendsto (fun x : ℝ => (1 + x) * Real.exp x) atBot (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.add hxexp
    rw [show (0 : ℝ) + 0 = 0 by norm_num] at h
    simpa [add_mul, one_mul] using h
  have hden : Tendsto (fun x : ℝ => Real.exp x - 1) atBot (𝓝 (-1)) := by
    have h : Tendsto (fun x : ℝ => Real.exp x - 1) atBot (𝓝 (0 - 1)) :=
      Real.tendsto_exp_atBot.sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h
  have hquot : Tendsto (fun x : ℝ => (1 + x) * Real.exp x / (Real.exp x - 1))
      atBot (𝓝 0) := by
    have h := hnum.div hden (by norm_num : (-1 : ℝ) ≠ 0)
    convert h using 1
    norm_num
  have hEq : curve23 =ᶠ[atBot]
      (fun x : ℝ => (1 + x) * Real.exp x / (Real.exp x - 1)) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    have hexp_ne : Real.exp x ≠ 0 := Real.exp_ne_zero x
    have hxexp_ne : Real.exp x - 1 ≠ 0 := by
      have : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
      linarith
    dsimp [curve23]
    rw [Real.exp_neg]
    field_simp [hexp_ne, hxexp_ne]
  exact Tendsto.congr' hEq.symm hquot

private lemma tendsto_curve23_right : Tendsto curve23 (𝓝[>] 0) atTop := by
  have hcont_den : ContinuousAt (fun x : ℝ => 1 - Real.exp (-x)) 0 :=
    continuousAt_const.sub ((Real.continuous_exp.comp continuous_neg).continuousAt)
  have hden_t : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) (𝓝[>] (0 : ℝ))
        (𝓝 (1 - Real.exp (-(0 : ℝ)))) :=
      hcont_den.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
    simpa using h2
  have hden_gt : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_t (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxpos : 0 < x := hx
      have hexp : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      simpa using sub_pos.mpr hexp)
  have hden_inv : Tendsto (fun x : ℝ => (1 - Real.exp (-x))⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    hden_gt.inv_tendsto_nhdsGT_zero
  have hnum_t : Tendsto (fun x : ℝ => 1 + x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont_num : ContinuousAt (fun x : ℝ => 1 + x) 0 :=
      continuousAt_const.add continuousAt_id
    have h2 : Tendsto (fun x : ℝ => 1 + x) (𝓝[>] (0 : ℝ)) (𝓝 (1 + (0 : ℝ))) :=
      hcont_num.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
    simpa using h2
  have hprod := Filter.Tendsto.pos_mul_atTop (C := (1 : ℝ)) one_pos hnum_t hden_inv
  refine hprod.congr fun x => ?_
  simp [curve23, div_eq_mul_inv]

private lemma tendsto_curve23_left : Tendsto curve23 (𝓝[<] 0) atBot := by
  have hcont_den : ContinuousAt (fun x : ℝ => 1 - Real.exp (-x)) 0 :=
    continuousAt_const.sub ((Real.continuous_exp.comp continuous_neg).continuousAt)
  have hden_t : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) (𝓝[<] (0 : ℝ))
        (𝓝 (1 - Real.exp (-(0 : ℝ)))) :=
      hcont_den.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Iio 0))
    simpa using h2
  have hden_lt : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) (𝓝[<] (0 : ℝ)) (𝓝[<] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_t (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxneg : x < 0 := hx
      have hexp : 1 < Real.exp (-x) := Real.one_lt_exp_iff.mpr (by linarith)
      simpa using sub_neg.mpr hexp)
  have hden_inv : Tendsto (fun x : ℝ => (1 - Real.exp (-x))⁻¹) (𝓝[<] (0 : ℝ)) atBot :=
    hden_lt.inv_tendsto_nhdsLT_zero
  have hnum_t : Tendsto (fun x : ℝ => 1 + x) (𝓝[<] (0 : ℝ)) (𝓝 1) := by
    have hcont_num : ContinuousAt (fun x : ℝ => 1 + x) 0 :=
      continuousAt_const.add continuousAt_id
    have h2 : Tendsto (fun x : ℝ => 1 + x) (𝓝[<] (0 : ℝ)) (𝓝 (1 + (0 : ℝ))) :=
      hcont_num.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Iio 0))
    simpa using h2
  have hprod := Filter.Tendsto.pos_mul_atBot (C := (1 : ℝ)) one_pos hnum_t hden_inv
  refine hprod.congr fun x => ?_
  simp [curve23, div_eq_mul_inv]

private lemma tendsto_curve23_atTop : Tendsto curve23 atTop atTop := by
  have hnum : Tendsto (fun x : ℝ => 1 + x) atTop atTop :=
    tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
  have hexp : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hden : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  have hden_inv : Tendsto (fun x : ℝ => (1 - Real.exp (-x))⁻¹) atTop (𝓝 1) := by
    simpa using hden.inv₀ one_ne_zero
  have hprod := Filter.Tendsto.atTop_mul_pos (C := (1 : ℝ)) one_pos hnum hden_inv
  refine hprod.congr fun x => ?_
  simp [curve23, div_eq_mul_inv]

private lemma continuousAt_curve23_of_ne_zero {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ContinuousAt curve23 x₀ := by
  have hnum : ContinuousAt (fun x : ℝ => 1 + x) x₀ :=
    continuousAt_const.add continuousAt_id
  have hden : ContinuousAt (fun x : ℝ => 1 - Real.exp (-x)) x₀ :=
    continuousAt_const.sub ((Real.continuous_exp.comp continuous_neg).continuousAt)
  have hden_ne : 1 - Real.exp (-x₀) ≠ 0 := by
    intro h
    have hexp : Real.exp (-x₀) = Real.exp 0 := by
      rw [Real.exp_zero]
      linarith
    have hneg : -x₀ = 0 := Real.exp_injective hexp
    exact hx₀ (neg_eq_zero.mp hneg)
  exact hnum.div hden hden_ne

theorem p2_3 : p2_3_stmt :=
  ⟨tendsto_curve23_atBot, tendsto_curve23_atTop, tendsto_curve23_right,
    tendsto_curve23_left, fun _ hx₀ => continuousAt_curve23_of_ne_zero hx₀⟩

end

end awesome_exams.ma117.final.y2015_fall.p2_3
