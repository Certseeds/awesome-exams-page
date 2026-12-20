module

public import awesome_exams.ma117.final.y2019_fall.p4.statement
import Mathlib.Tactic.Lemma
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p4

open Filter
open scoped Topology

public section

private noncomputable abbrev F4 (x : ℝ) : ℝ := Real.arctan x - x

private noncomputable abbrev G4 (x : ℝ) : ℝ := x * Real.tan x ^ 2

private lemma hasDerivAt_F4 (x : ℝ) :
    HasDerivAt F4 (1 / (1 + x ^ 2) - 1) x := by
  have h := (Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)
  convert h using 1
  funext y
  rfl

private lemma hasDerivAt_G4 (x : ℝ) (hcos : Real.cos x ≠ 0) :
    HasDerivAt G4
      (Real.tan x ^ 2 + x * (2 * Real.tan x * (1 / Real.cos x ^ 2))) x := by
  have htan := Real.hasDerivAt_tan hcos
  have hsq : HasDerivAt (fun y : ℝ => Real.tan y ^ 2)
      (2 * Real.tan x * (1 / Real.cos x ^ 2)) x := by
    convert htan.pow 2 using 1
    norm_num
  have hmul := (hasDerivAt_id x).mul hsq
  have hfun : (id * fun y : ℝ => Real.tan y ^ 2) = fun y : ℝ => y * Real.tan y ^ 2 := by
    funext y
    rfl
  rw [hfun] at hmul
  simpa [G4, one_div] using hmul

private lemma deriv_G4_ne_zero {x : ℝ} (hx0 : x ≠ 0)
    (hxI : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    deriv G4 x ≠ 0 := by
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hxI
  have hcos_ne : Real.cos x ≠ 0 := hcos_pos.ne'
  have hderiv : deriv G4 x =
      Real.tan x ^ 2 + x * (2 * Real.tan x * (1 / Real.cos x ^ 2)) :=
    (hasDerivAt_G4 x hcos_ne).deriv
  rw [hderiv]
  have htan_ne : Real.tan x ≠ 0 := by
    intro htan0
    have hsin : Real.sin x = 0 := by
      rw [Real.tan_eq_sin_div_cos] at htan0
      have := div_eq_zero_iff.mp htan0
      rcases this with h | h
      · exact h
      · exact absurd h hcos_ne
    rcases lt_or_gt_of_ne hx0 with hxlt | hxgt
    · have hneg : Real.sin x < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt hxlt (by linarith [hxI.1, Real.pi_pos])
      linarith
    · have hpos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hxgt (by linarith [hxI.2, Real.pi_pos])
      linarith
  have hx_tan_pos : 0 < x * Real.tan x := by
    rcases lt_or_gt_of_ne hx0 with hxlt | hxgt
    · have hsin : Real.sin x < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt hxlt (by linarith [hxI.1, Real.pi_pos])
      have htan : Real.tan x < 0 := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_neg_of_neg_of_pos hsin hcos_pos
      exact mul_pos_of_neg_of_neg hxlt htan
    · have hsin : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hxgt (by linarith [hxI.2, Real.pi_pos])
      have htan : 0 < Real.tan x := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_pos hsin hcos_pos
      exact mul_pos hxgt htan
  have h1 : 0 < Real.tan x ^ 2 := sq_pos_of_ne_zero htan_ne
  have h2 : 0 < 2 * (x * Real.tan x) / Real.cos x ^ 2 := by
    have hcos2 : 0 < Real.cos x ^ 2 := sq_pos_of_ne_zero hcos_ne
    positivity
  have hsum : 0 < Real.tan x ^ 2 + 2 * (x * Real.tan x) / Real.cos x ^ 2 := by
    linarith
  have heq : Real.tan x ^ 2 + x * (2 * Real.tan x * (1 / Real.cos x ^ 2)) =
      Real.tan x ^ 2 + 2 * (x * Real.tan x) / Real.cos x ^ 2 := by
    field_simp [hcos_ne]
  rw [heq]
  exact hsum.ne'

theorem p4_1 : p4_1_stmt := by
  have hIoo : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ x ≠ 0 := by
    refine Eventually.and ?_ ?_
    · exact eventually_nhdsWithin_of_eventually_nhds
        (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
    · exact self_mem_nhdsWithin
  have hdf : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), DifferentiableAt ℝ F4 x :=
    Eventually.of_forall fun x => (hasDerivAt_F4 x).differentiableAt
  have hg' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), deriv G4 x ≠ 0 := by
    filter_upwards [hIoo] with x hx
    exact deriv_G4_ne_zero hx.2 hx.1
  have hF0 : HasDerivAt F4 0 0 := by
    have := hasDerivAt_F4 0
    simpa [F4] using this
  have hG0 : HasDerivAt G4 0 0 := by
    have := hasDerivAt_G4 0 (by simp)
    simpa [G4] using this
  have hfa : Tendsto F4 (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa [F4] using hF0.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := (0 : ℝ)))
  have hga : Tendsto G4 (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa [G4] using hG0.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := (0 : ℝ)))
  have hnum : Tendsto (fun x : ℝ => -1 / (1 + x ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 (-1)) := by
    have hden : Tendsto (fun x : ℝ => 1 + x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have hc : Continuous (fun x : ℝ => 1 + x ^ 2) := by fun_prop
      simpa using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := (0 : ℝ)))
    have hconst : Tendsto (fun _ : ℝ => (-1 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 (-1)) :=
      tendsto_const_nhds
    have h := hconst.div hden one_ne_zero
    convert h using 1
    congr 1
    norm_num
  have htan : Tendsto (fun x : ℝ => Real.tan x / x) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
    Real.tendsto_tan_div_nhdsNE_zero
  have hcosinv : Tendsto (fun x : ℝ => 1 / Real.cos x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hc : Tendsto (fun x : ℝ => Real.cos x) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using Real.continuous_cos.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := (0 : ℝ)))
    have hc2 : Tendsto (fun x : ℝ => Real.cos x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using hc.pow 2
    have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds
    have h := hconst.div hc2 one_ne_zero
    convert h using 1
    congr 1
    norm_num
  have hB : Tendsto (fun x : ℝ =>
      (Real.tan x / x) ^ 2 + 2 * (Real.tan x / x) * (1 / Real.cos x ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (3 : ℝ)) := by
    have h := (htan.pow 2).add ((htan.const_mul 2).mul hcosinv)
    convert h using 1
    norm_num
  have hlim : Tendsto (fun x : ℝ =>
      (-1 / (1 + x ^ 2)) /
        ((Real.tan x / x) ^ 2 + 2 * (Real.tan x / x) * (1 / Real.cos x ^ 2)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-1 / 3)) := by
    have h := hnum.div hB (by norm_num : (3 : ℝ) ≠ 0)
    convert h using 1
  have hratio : Tendsto (fun x : ℝ => deriv F4 x / deriv G4 x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-1 / 3)) := by
    refine hlim.congr' ?_
    filter_upwards [hIoo] with x hx
    have hx0 : x ≠ 0 := hx.2
    have hcos : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo hx.1).ne'
    rw [(hasDerivAt_F4 x).deriv, (hasDerivAt_G4 x hcos).deriv]
    field_simp [hx0, hcos]
    ring
  exact deriv.lhopital_zero_nhdsNE hdf hg' hfa hga hratio

theorem p4_2 : p4_2_stmt := by
  have h0 : Tendsto (fun x : ℝ => (1 + 100 / x) ^ x) atTop (𝓝 (Real.exp 100)) := by
    simpa using Real.tendsto_one_add_div_rpow_exp 100
  have h1 : Tendsto (fun x : ℝ => ((1 + 100 / x) ^ x) ^ 100) atTop
      (𝓝 ((Real.exp 100) ^ 100)) := h0.pow 100
  have hexp : (Real.exp 100) ^ 100 = Real.exp 10000 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have heq : (fun x : ℝ => Real.rpow (x + 100) (100 * x) / Real.rpow x (100 * x))
      =ᶠ[atTop] fun x : ℝ => ((1 + 100 / x) ^ x) ^ 100 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : x ≠ 0 := hx.ne'
    have hpos100 : 0 ≤ 1 + 100 / x := by positivity
    change (x + 100) ^ (100 * x) / x ^ (100 * x) = ((1 + 100 / x) ^ x) ^ 100
    rw [← Real.div_rpow (by linarith : 0 ≤ x + 100) hx.le (100 * x)]
    have hdiv : (x + 100) / x = 1 + 100 / x := by field_simp [hx0]
    rw [hdiv, mul_comm 100 x, Real.rpow_mul hpos100]
    norm_num
  have h2 : Tendsto (fun x : ℝ => ((1 + 100 / x) ^ x) ^ 100) atTop
      (𝓝 (Real.exp 10000)) := by
    simpa [hexp] using h1
  exact h2.congr' heq.symm

theorem p4 : p4_stmt := ⟨p4_1, p4_2⟩

end

end awesome_exams.ma117.final.y2019_fall.p4
