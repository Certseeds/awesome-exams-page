module

public import awesome_exams.ma117.final.y2019_fall.p3.statement
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p3

open Filter
open scoped Topology

public section

private lemma cos_pi_div_four_ne_zero : Real.cos (Real.pi / 4) ≠ 0 := by
  rw [Real.cos_pi_div_four]
  positivity

private lemma slope_left_eq (a b : ℝ) :
    slope (piecewiseF a b) (Real.pi / 4) =ᶠ[𝓝[<] (Real.pi / 4)]
      slope (fun x : ℝ => a * Real.sin x) (Real.pi / 4) := by
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxle : x ≤ Real.pi / 4 := le_of_lt hx
  simp [slope, piecewiseF, hxle]

private lemma slope_right_eq (a b : ℝ)
    (hvalc : a * Real.sin (Real.pi / 4) = 1 + b * Real.tan (Real.pi / 4)) :
    slope (piecewiseF a b) (Real.pi / 4) =ᶠ[𝓝[>] (Real.pi / 4)]
      slope (fun x : ℝ => 1 + b * Real.tan x) (Real.pi / 4) := by
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxgt : Real.pi / 4 < x := hx
  simp only [slope_def_field]
  have hp : piecewiseF a b x = 1 + b * Real.tan x := by
    simp [piecewiseF, not_le.mpr hxgt]
  have hc : piecewiseF a b (Real.pi / 4) =
      1 + b * Real.tan (Real.pi / 4) := by
    simpa [piecewiseF] using hvalc
  rw [hp, hc]

private lemma tendsto_slope_left (a b : ℝ) :
    Tendsto (slope (piecewiseF a b) (Real.pi / 4)) (𝓝[<] (Real.pi / 4))
      (𝓝 (a * Real.cos (Real.pi / 4))) := by
  have hL : HasDerivAt (fun x : ℝ => a * Real.sin x)
      (a * Real.cos (Real.pi / 4)) (Real.pi / 4) := by
    have h := (Real.hasDerivAt_sin (Real.pi / 4)).const_mul a
    simpa using h
  have hs : Tendsto (slope (fun x : ℝ => a * Real.sin x) (Real.pi / 4))
      (𝓝[<] (Real.pi / 4)) (𝓝 (a * Real.cos (Real.pi / 4))) :=
    hL.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (Real.pi / 4))
  exact hs.congr' (slope_left_eq a b).symm

private lemma tendsto_slope_right (a b : ℝ)
    (hvalc : a * Real.sin (Real.pi / 4) = 1 + b * Real.tan (Real.pi / 4)) :
    Tendsto (slope (piecewiseF a b) (Real.pi / 4)) (𝓝[>] (Real.pi / 4))
      (𝓝 (b * (1 / Real.cos (Real.pi / 4) ^ 2))) := by
  have hR : HasDerivAt (fun x : ℝ => 1 + b * Real.tan x)
      (b * (1 / Real.cos (Real.pi / 4) ^ 2)) (Real.pi / 4) := by
    have h1 : HasDerivAt (fun x : ℝ => Real.tan x)
        (1 / Real.cos (Real.pi / 4) ^ 2) (Real.pi / 4) :=
      Real.hasDerivAt_tan cos_pi_div_four_ne_zero
    have h2 : HasDerivAt (fun x : ℝ => b * Real.tan x)
        (b * (1 / Real.cos (Real.pi / 4) ^ 2)) (Real.pi / 4) := by
      have h := h1.const_mul b
      simpa using h
    have h3 : HasDerivAt (fun x : ℝ => 1 + b * Real.tan x)
        (b * (1 / Real.cos (Real.pi / 4) ^ 2)) (Real.pi / 4) := by
      have h := h2.const_add 1
      simpa [add_comm] using h
    exact h3
  have hs : Tendsto (slope (fun x : ℝ => 1 + b * Real.tan x) (Real.pi / 4))
      (𝓝[>] (Real.pi / 4)) (𝓝 (b * (1 / Real.cos (Real.pi / 4) ^ 2))) :=
    hR.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (Real.pi / 4))
  exact hs.congr' (slope_right_eq a b hvalc).symm

theorem p3 : p3_stmt := by
  intro a b
  constructor
  · intro h
    have hcont := h.continuousAt
    have hcos_ne := cos_pi_div_four_ne_zero
    have hR_cont : HasDerivAt (fun x : ℝ => 1 + b * Real.tan x)
        (b * (1 / Real.cos (Real.pi / 4) ^ 2)) (Real.pi / 4) := by
      have h1 : HasDerivAt (fun x : ℝ => Real.tan x)
          (1 / Real.cos (Real.pi / 4) ^ 2) (Real.pi / 4) :=
        Real.hasDerivAt_tan hcos_ne
      have h2 : HasDerivAt (fun x : ℝ => b * Real.tan x)
          (b * (1 / Real.cos (Real.pi / 4) ^ 2)) (Real.pi / 4) := by
        have h := h1.const_mul b
        simpa using h
      have h3 : HasDerivAt (fun x : ℝ => 1 + b * Real.tan x)
          (b * (1 / Real.cos (Real.pi / 4) ^ 2)) (Real.pi / 4) := by
        have h := h2.const_add 1
        simpa [add_comm] using h
      exact h3
    have hright1 : Tendsto (piecewiseF a b) (𝓝[>] (Real.pi / 4))
        (𝓝 (piecewiseF a b (Real.pi / 4))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have heq_right : (piecewiseF a b) =ᶠ[𝓝[>] (Real.pi / 4)]
        fun x : ℝ => 1 + b * Real.tan x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxgt : Real.pi / 4 < x := hx
      simp [piecewiseF, not_le.mpr hxgt]
    have hright2 : Tendsto (fun x : ℝ => 1 + b * Real.tan x)
        (𝓝[>] (Real.pi / 4)) (𝓝 (piecewiseF a b (Real.pi / 4))) :=
      hright1.congr' heq_right
    have hright3 : Tendsto (fun x : ℝ => 1 + b * Real.tan x)
        (𝓝[>] (Real.pi / 4)) (𝓝 (1 + b * Real.tan (Real.pi / 4))) :=
      hR_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hval_raw : piecewiseF a b (Real.pi / 4) =
        1 + b * Real.tan (Real.pi / 4) :=
      tendsto_nhds_unique hright2 hright3
    have hval : a * Real.sin (Real.pi / 4) = 1 + b * Real.tan (Real.pi / 4) := by
      simpa [piecewiseF] using hval_raw
    have hslope_ne : Tendsto (slope (piecewiseF a b) (Real.pi / 4))
        (𝓝[≠] (Real.pi / 4)) (𝓝 (deriv (piecewiseF a b) (Real.pi / 4))) :=
      h.hasDerivAt.tendsto_slope
    have hslope_left : Tendsto (slope (piecewiseF a b) (Real.pi / 4))
        (𝓝[<] (Real.pi / 4)) (𝓝 (deriv (piecewiseF a b) (Real.pi / 4))) :=
      hslope_ne.mono_left (nhdsLT_le_nhdsNE (Real.pi / 4))
    have hslope_right : Tendsto (slope (piecewiseF a b) (Real.pi / 4))
        (𝓝[>] (Real.pi / 4)) (𝓝 (deriv (piecewiseF a b) (Real.pi / 4))) :=
      hslope_ne.mono_left (nhdsGT_le_nhdsNE (Real.pi / 4))
    have hderiv_left : deriv (piecewiseF a b) (Real.pi / 4) =
        a * Real.cos (Real.pi / 4) :=
      tendsto_nhds_unique hslope_left (tendsto_slope_left a b)
    have hderiv_right : deriv (piecewiseF a b) (Real.pi / 4) =
        b * (1 / Real.cos (Real.pi / 4) ^ 2) :=
      tendsto_nhds_unique hslope_right (tendsto_slope_right a b hval)
    have hderiv_eq : a * Real.cos (Real.pi / 4) =
        b * (1 / Real.cos (Real.pi / 4) ^ 2) :=
      hderiv_left.symm.trans hderiv_right
    rw [Real.sin_pi_div_four, Real.tan_pi_div_four] at hval
    rw [Real.cos_pi_div_four] at hderiv_eq
    simp only [mul_one] at hval
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqinv : (1 / (Real.sqrt 2 / 2) ^ 2) = 2 := by
      rw [div_pow, hs2]
      norm_num
    rw [hsqinv] at hderiv_eq
    have hb : b = 1 := by linarith
    have ha : a = 2 * Real.sqrt 2 := by
      rw [hb] at hval
      have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      nlinarith [hval, hs2, hs2pos]
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hvalc : (2 * Real.sqrt 2) * Real.sin (Real.pi / 4) =
        1 + 1 * Real.tan (Real.pi / 4) := by
      rw [Real.sin_pi_div_four, Real.tan_pi_div_four]
      ring_nf
      nlinarith [hs2]
    have hleft : Tendsto (slope (piecewiseF (2 * Real.sqrt 2) 1) (Real.pi / 4))
        (𝓝[<] (Real.pi / 4)) (𝓝 (2 : ℝ)) := by
      have h := tendsto_slope_left (2 * Real.sqrt 2) 1
      have hval : (2 * Real.sqrt 2) * Real.cos (Real.pi / 4) = 2 := by
        rw [Real.cos_pi_div_four]
        ring_nf
        nlinarith [hs2]
      rw [hval] at h
      exact h
    have hright : Tendsto (slope (piecewiseF (2 * Real.sqrt 2) 1) (Real.pi / 4))
        (𝓝[>] (Real.pi / 4)) (𝓝 (2 : ℝ)) := by
      have h := tendsto_slope_right (2 * Real.sqrt 2) 1 hvalc
      have hval : (1 : ℝ) * (1 / Real.cos (Real.pi / 4) ^ 2) = 2 := by
        rw [Real.cos_pi_div_four]
        have hs2' : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [div_pow, hs2']
        norm_num
      rw [hval] at h
      exact h
    have hderiv : HasDerivAt (piecewiseF (2 * Real.sqrt 2) 1) 2 (Real.pi / 4) := by
      rw [hasDerivAt_iff_tendsto_slope_left_right]
      exact ⟨hleft, hright⟩
    exact hderiv.differentiableAt

end

end awesome_exams.ma117.final.y2019_fall.p3
