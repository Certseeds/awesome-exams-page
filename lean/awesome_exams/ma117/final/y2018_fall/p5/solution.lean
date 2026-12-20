module

public import awesome_exams.ma117.final.y2018_fall.p5.statement
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p5

open Filter
open scoped Topology

public section

private noncomputable def T (x : ℝ) : ℝ := Real.tan (2 * x) - 2 * x

private lemma eventually_cos_two_ne_zero :
    ∀ᶠ x in 𝓝[≠] (0 : ℝ), Real.cos (2 * x) ≠ 0 := by
  have hcont : ContinuousAt (fun x : ℝ => Real.cos (2 * x)) 0 := by fun_prop
  have h : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos (2 * x) ≠ 0 := by
    apply hcont.eventually_ne
    norm_num
  exact eventually_nhdsWithin_of_eventually_nhds h

private lemma hasDerivAt_T (x : ℝ) (hc : Real.cos (2 * x) ≠ 0) :
    HasDerivAt T (2 / Real.cos (2 * x) ^ 2 - 2) x := by
  unfold T
  have h_in : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h_out := Real.hasDerivAt_tan (x := 2 * x) hc
  have htan : HasDerivAt (fun y : ℝ => Real.tan (2 * y))
      (2 / Real.cos (2 * x) ^ 2) x := by
    have h := h_out.comp x h_in
    have hval : (1 / Real.cos (2 * x) ^ 2) * 2 = 2 / Real.cos (2 * x) ^ 2 := by ring
    rw [hval] at h
    simpa [Function.comp_def] using h
  convert htan.sub h_in using 1

private lemma tendsto_tan_two_div_x :
    Tendsto (fun x : ℝ => Real.tan (2 * x) / x) (𝓝[≠] (0 : ℝ)) (𝓝 (2 : ℝ)) := by
  have h_in : HasDerivAt (fun y : ℝ => 2 * y) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have htan0 : Real.cos (2 * 0) ≠ 0 := by norm_num
  have hderiv : HasDerivAt (fun x : ℝ => Real.tan (2 * x)) 2 0 := by
    have h := (Real.hasDerivAt_tan (x := 2 * 0) htan0).comp 0 h_in
    have hval : (1 / Real.cos (2 * 0) ^ 2) * 2 = 2 := by norm_num
    rw [hval] at h
    simpa [Function.comp_def] using h
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  refine Tendsto.congr (fun x => ?_) hslope
  rw [slope_def_field]
  simp [Real.tan_zero]

private lemma tendsto_tan_two_sub_id_div_cube :
    Tendsto (fun x : ℝ => (Real.tan (2 * x) - 2 * x) / x ^ 3)
      (𝓝[≠] (0 : ℝ)) (𝓝 (8 / 3 : ℝ)) := by
  have hf_deriv : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
      HasDerivAt T (2 / Real.cos (2 * x) ^ 2 - 2) x := by
    filter_upwards [eventually_cos_two_ne_zero] with x hc
    exact hasDerivAt_T x hc
  have hg_deriv : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    refine Eventually.of_forall fun x => ?_
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 x)
  have hg_ne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 3 * x ^ 2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)
  have hf_lim : Tendsto T (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc0 : Real.cos (2 * 0) ≠ 0 := by norm_num
    have hd := hasDerivAt_T 0 hc0
    have hcont := hd.continuousAt
    have h : Tendsto T (𝓝[≠] (0 : ℝ)) (𝓝 (T 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [T] using h
  have hg_lim : Tendsto (fun x : ℝ => x ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ 3) 0 := by fun_prop
    have h : Tendsto (fun x : ℝ => x ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 3)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  have hquot_lim : Tendsto
      (fun x : ℝ => (2 / Real.cos (2 * x) ^ 2 - 2) / (3 * x ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (8 / 3 : ℝ)) := by
    have hsq : Tendsto (fun x : ℝ => (Real.tan (2 * x) / x) ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (4 : ℝ)) := by
      have h := tendsto_tan_two_div_x.pow 2
      convert h using 2
      norm_num
    have hmul : Tendsto (fun x : ℝ => ((2 : ℝ) / 3) * (Real.tan (2 * x) / x) ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (((2 : ℝ) / 3) * 4)) :=
      tendsto_const_nhds.mul hsq
    have hmul' : Tendsto (fun x : ℝ => ((2 : ℝ) / 3) * (Real.tan (2 * x) / x) ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (8 / 3 : ℝ)) := by
      convert hmul using 2
      norm_num
    refine Tendsto.congr' ?_ hmul'
    filter_upwards [self_mem_nhdsWithin, eventually_cos_two_ne_zero] with x hx hc
    have hx0 : x ≠ 0 := hx
    have hs : Real.sin (2 * x) ^ 2 + Real.cos (2 * x) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (2 * x)
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    nlinarith [hs]
  have h := HasDerivAt.lhopital_zero_nhdsNE (a := (0 : ℝ)) (f := T)
    (g := fun y : ℝ => y ^ 3) (f' := fun x : ℝ => 2 / Real.cos (2 * x) ^ 2 - 2)
    (g' := fun x : ℝ => 3 * x ^ 2) hf_deriv hg_deriv hg_ne hf_lim hg_lim hquot_lim
  refine Tendsto.congr' ?_ h
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [T]

private lemma tendsto_sin_mul_div (b : ℝ) :
    Tendsto (fun x : ℝ => Real.sin (b * x) / x) (𝓝[≠] (0 : ℝ)) (𝓝 b) := by
  have h_in : HasDerivAt (fun y : ℝ => b * y) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
  have h_out := Real.hasDerivAt_sin (b * 0)
  have hderiv : HasDerivAt (fun x : ℝ => Real.sin (b * x)) b 0 := by
    have h := h_out.comp 0 h_in
    simpa [Function.comp_def] using h
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  refine Tendsto.congr (fun x => ?_) hslope
  rw [slope_def_field]
  simp [Real.sin_zero]

theorem p5 : p5_stmt := by
  intro a b
  constructor
  · intro hF
    have hx2_lim : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hcont : ContinuousAt (fun x : ℝ => x ^ 2) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hx2F_zero : Tendsto (fun x : ℝ => x ^ 2 * F a b x)
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h := hx2_lim.mul hF
      simpa using h
    have hsin_zero : Tendsto (fun x : ℝ => Real.sin (b * x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hcont : ContinuousAt (fun x : ℝ => Real.sin (b * x)) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hx_zero : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hxsin_zero : Tendsto (fun x : ℝ => x * Real.sin (b * x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h := hx_zero.mul hsin_zero
      simpa using h
    have hlim1 : Tendsto
        (fun x : ℝ => Real.tan (2 * x) / x + a + x * Real.sin (b * x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (2 + a + 0)) :=
      (tendsto_tan_two_div_x.add tendsto_const_nhds).add hxsin_zero
    have hx2F_eq : Tendsto (fun x : ℝ => x ^ 2 * F a b x)
        (𝓝[≠] (0 : ℝ)) (𝓝 (2 + a + 0)) := by
      refine Tendsto.congr' ?_ hlim1
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx
      unfold F
      field_simp [hx0]
    have ha_eq : 2 + a + 0 = 0 := tendsto_nhds_unique hx2F_eq hx2F_zero
    have ha : a = -2 := by linarith
    rw [ha] at hF
    have hL1 := tendsto_tan_two_sub_id_div_cube
    have hdiff : Tendsto
        (fun x : ℝ => F (-2) b x - (Real.tan (2 * x) - 2 * x) / x ^ 3)
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 - 8 / 3 : ℝ)) := hF.sub hL1
    have hdiff' : Tendsto
        (fun x : ℝ => F (-2) b x - (Real.tan (2 * x) - 2 * x) / x ^ 3)
        (𝓝[≠] (0 : ℝ)) (𝓝 (-(8 / 3) : ℝ)) := by
      convert hdiff using 2
      ring
    have hsin_div : Tendsto (fun x : ℝ => Real.sin (b * x) / x)
        (𝓝[≠] (0 : ℝ)) (𝓝 (-(8 / 3) : ℝ)) := by
      refine Tendsto.congr' ?_ hdiff'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx
      unfold F
      field_simp [hx0]
      ring
    have hb_lim := tendsto_sin_mul_div b
    have hb_eq : b = -(8 / 3) := tendsto_nhds_unique hb_lim hsin_div
    exact ⟨ha, hb_eq⟩
  · rintro ⟨ha, hb⟩
    subst ha
    subst hb
    have hL1 := tendsto_tan_two_sub_id_div_cube
    have hS := tendsto_sin_mul_div (-(8 / 3 : ℝ))
    have hsum : Tendsto
        (fun x : ℝ => (Real.tan (2 * x) - 2 * x) / x ^ 3 + Real.sin (-(8 / 3) * x) / x)
        (𝓝[≠] (0 : ℝ)) (𝓝 (8 / 3 + -(8 / 3))) := hL1.add hS
    have hsum' : Tendsto
        (fun x : ℝ => (Real.tan (2 * x) - 2 * x) / x ^ 3 + Real.sin (-(8 / 3) * x) / x)
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      convert hsum using 2
      ring
    refine Tendsto.congr' ?_ hsum'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    unfold F
    field_simp [hx0]
    ring

end

end awesome_exams.ma117.final.y2018_fall.p5
