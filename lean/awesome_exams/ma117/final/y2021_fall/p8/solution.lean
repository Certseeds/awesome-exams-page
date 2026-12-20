module

public import awesome_exams.ma117.final.y2021_fall.p8.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p8

open Filter
open scoped Topology

public section

private noncomputable def f8 : ℝ → ℝ := fun t => Real.log (1 + t) - t + t ^ 2 / 2

private lemma f8_deriv (t : ℝ) (ht : -1 < t) :
    HasDerivAt f8 (t ^ 2 / (1 + t)) t := by
  have hden : 1 + t ≠ 0 := by linarith
  have hlin : HasDerivAt (fun z : ℝ => 1 + z) 1 t := by
    have := (hasDerivAt_id' t).const_add 1
    simpa using this
  have hlog0 := HasDerivAt.comp t (Real.hasDerivAt_log (x := 1 + t) hden) hlin
  have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + t)) t := by
    have h0 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) ((1 + t)⁻¹ * 1) t := by
      simpa [Function.comp_def] using hlog0
    convert h0 using 1
    rw [mul_one, one_div]
  have hz : HasDerivAt (fun z : ℝ => z) 1 t := hasDerivAt_id' t
  have hsub : HasDerivAt (fun z : ℝ => Real.log (1 + z) - z) (1 / (1 + t) - 1) t :=
    hlog.sub hz
  have hsq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) t t := by
    have h := (hasDerivAt_pow 2 t).div_const 2
    convert h using 1
    ring
  have hsum := hsub.add hsq
  convert hsum using 1
  · funext z
    simp only [Pi.add_apply]
    unfold f8
    ring
  · field_simp [hden]
    ring

private lemma f8_cont_on : ContinuousOn f8 (Set.Ioi (-1 : ℝ)) := by
  have hdiff : DifferentiableOn ℝ f8 (Set.Ioi (-1 : ℝ)) := by
    intro t ht
    exact (f8_deriv t ht).differentiableAt.differentiableWithinAt
  exact hdiff.continuousOn

private lemma f8_bound (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |f8 x| ≤ 2 * |x| ^ 3 := by
  have hxleft : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have hxright : x ≤ (1 / 2 : ℝ) := (abs_le.mp hx).2
  rcases lt_trichotomy x 0 with hxneg | hxzero | hxpos
  · -- x < 0
    have hfc : ContinuousOn f8 (Set.Icc x 0) := by
      apply f8_cont_on.mono
      intro t ht
      obtain ⟨ht1, _⟩ := ht
      rw [Set.mem_Ioi]
      linarith
    have hderiv : ∀ t ∈ Set.Ioo x 0, HasDerivAt f8 (t ^ 2 / (1 + t)) t := by
      intro t ht
      exact f8_deriv t (by linarith [ht.1])
    obtain ⟨c, hc, hceq⟩ :=
      exists_hasDerivAt_eq_slope (f8) (fun t : ℝ => t ^ 2 / (1 + t)) hxneg hfc hderiv
    have hf80 : f8 0 = 0 := by unfold f8; simp
    have hcpos : 1 + c > 0 := by linarith [hc.1]
    have hcneg : c < 0 := hc.2
    have hcx : x < c := hc.1
    have hcsq : c ^ 2 ≤ x ^ 2 := by
      have h1 : 0 < -c := by linarith
      have h2 : -c < -x := by linarith
      have h3 : (-c) ^ 2 ≤ (-x) ^ 2 := by
        have := mul_le_mul (le_of_lt h2) (le_of_lt h2) (le_of_lt h1) (by linarith)
        nlinarith
      nlinarith [h3]
    have hboundt : c ^ 2 / (1 + c) ≤ 2 * x ^ 2 := by
      have hdenhalf : (1 : ℝ) / 2 ≤ 1 + c := by linarith
      have hdivle : c ^ 2 / (1 + c) ≤ c ^ 2 / (1 / 2 : ℝ) := by
        apply div_le_div_of_nonneg_left (sq_nonneg c) (by norm_num) hdenhalf
      have hhalf : c ^ 2 / (1 / 2 : ℝ) = 2 * c ^ 2 := by ring
      have hx2 : c ^ 2 ≤ x ^ 2 := hcsq
      have hx2nn : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith
    have hrhs : (f8 0 - f8 x) / (0 - x) = f8 x / x := by
      rw [hf80]
      field_simp [hxneg.ne]
      ring
    have hslope : f8 x / x = c ^ 2 / (1 + c) := (hceq.trans hrhs).symm
    have hf8_eq : f8 x = (c ^ 2 / (1 + c)) * x := by
      rw [← hslope]
      exact (div_mul_cancel₀ (f8 x) hxneg.ne).symm
    have hrat_nonneg : 0 ≤ c ^ 2 / (1 + c) := div_nonneg (sq_nonneg c) (le_of_lt hcpos)
    have h_abs : |f8 x| = (c ^ 2 / (1 + c)) * (-x) := by
      rw [hf8_eq, abs_mul, abs_of_nonneg hrat_nonneg, abs_of_neg hxneg]
    have hbound2 : (c ^ 2 / (1 + c)) * (-x) ≤ 2 * |x| ^ 3 := by
      have hxpos : 0 < -x := by linarith
      have hxabs : |x| = -x := abs_of_neg hxneg
      rw [hxabs]
      have := mul_le_mul_of_nonneg_right hboundt (le_of_lt hxpos)
      have hx_eq : x ^ 2 * (-x) = -x ^ 3 := by ring
      nlinarith
    linarith
  · subst hxzero
    have hf80 : f8 0 = 0 := by unfold f8; simp
    rw [hf80]
    simp
  · -- x > 0
    have hfc : ContinuousOn f8 (Set.Icc 0 x) := by
      apply f8_cont_on.mono
      intro t ht
      obtain ⟨ht1, _⟩ := ht
      rw [Set.mem_Ioi]
      linarith
    have hderiv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt f8 (t ^ 2 / (1 + t)) t := by
      intro t ht
      exact f8_deriv t (by linarith [ht.1])
    obtain ⟨c, hc, hceq⟩ :=
      exists_hasDerivAt_eq_slope (f8) (fun t : ℝ => t ^ 2 / (1 + t)) hxpos hfc hderiv
    have hf80 : f8 0 = 0 := by unfold f8; simp
    have hcpos : 0 < c := hc.1
    have hcx : c < x := hc.2
    have hcsq : c ^ 2 ≤ x ^ 2 := by
      have := mul_le_mul (le_of_lt hcx) (le_of_lt hcx) (le_of_lt hcpos) (by linarith)
      nlinarith
    have hboundt : c ^ 2 / (1 + c) ≤ 2 * x ^ 2 := by
      have hden : 1 ≤ 1 + c := by linarith
      have hdivle : c ^ 2 / (1 + c) ≤ c ^ 2 / 1 := by
        apply div_le_div_of_nonneg_left (sq_nonneg c) (by norm_num) hden
      have h1 : c ^ 2 / 1 = c ^ 2 := by ring
      have hx2nn : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith
    have hrhs : (f8 x - f8 0) / (x - 0) = f8 x / x := by
      rw [hf80, sub_zero, sub_zero]
    have hslope : f8 x / x = c ^ 2 / (1 + c) := (hceq.trans hrhs).symm
    have hf8_eq : f8 x = (c ^ 2 / (1 + c)) * x := by
      rw [← hslope]
      exact (div_mul_cancel₀ (f8 x) hxpos.ne').symm
    have hrat_nonneg : 0 ≤ c ^ 2 / (1 + c) := div_nonneg (sq_nonneg c) (by linarith)
    have h_abs : |f8 x| = (c ^ 2 / (1 + c)) * x := by
      rw [hf8_eq, abs_mul, abs_of_nonneg hrat_nonneg, abs_of_pos hxpos]
    have hbound2 : (c ^ 2 / (1 + c)) * x ≤ 2 * |x| ^ 3 := by
      have hxabs : |x| = x := abs_of_pos hxpos
      rw [hxabs]
      have := mul_le_mul_of_nonneg_right hboundt (le_of_lt hxpos)
      have hx_eq : x ^ 2 * x = x ^ 3 := by ring
      nlinarith
    linarith

private lemma tendsto_log_sub_self_div_sq :
    Tendsto (fun x : ℝ => (Real.log (1 + x) - x) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
  have hbound_e : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), |f8 x / x ^ 2| ≤ 2 * |x| := by
    have hIcc : Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ) :=
      Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ)) hIcc,
      self_mem_nhdsWithin] with x hxI hxne
    have hx2 : |x| ≤ 1 / 2 := abs_le.mpr (Set.mem_Icc.mp hxI)
    have hb := f8_bound x hx2
    have hxpos : 0 < |x| := abs_pos.mpr hxne
    have hsqeq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [abs_div, abs_of_nonneg (sq_nonneg x), hsqeq, div_le_iff₀ (by positivity : 0 < |x| ^ 2)]
    have hR : 2 * |x| * |x| ^ 2 = 2 * |x| ^ 3 := by ring
    rw [hR]
    exact hb
  have habs : Tendsto (fun x : ℝ => |x|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := (continuous_abs.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using h
  have hup : Tendsto (fun x : ℝ => 2 * |x|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul habs
    simpa using h
  have hlow : Tendsto (fun x : ℝ => -(2 * |x|)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hup.neg
  have hlow_ev : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), -(2 * |x|) ≤ f8 x / x ^ 2 := by
    filter_upwards [hbound_e] with x hx
    exact (abs_le.mp hx).1
  have hup_ev : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), f8 x / x ^ 2 ≤ 2 * |x| := by
    filter_upwards [hbound_e] with x hx
    exact (abs_le.mp hx).2
  have hf8_t : Tendsto (fun x : ℝ => f8 x / x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup hlow_ev hup_ev
  have hsub := hf8_t.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  have hsub' : Tendsto (fun x : ℝ => f8 x / x ^ 2 - (1 / 2 : ℝ))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
    convert hsub using 1
    norm_num
  have hEq : (fun x : ℝ => f8 x / x ^ 2 - (1 / 2 : ℝ)) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun x : ℝ => (Real.log (1 + x) - x) / x ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    unfold f8
    field_simp [hx0]
    ring
  exact Tendsto.congr' hEq hsub'

private lemma tendsto_log_one_add_div8 :
    Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hlog : HasDerivAt Real.log (1 : ℝ) 1 := by
    simpa using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
  have hs := hlog.tendsto_slope_zero
  convert hs using 1
  funext t
  rw [Real.log_one, sub_zero, smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm]

private lemma tendsto_exp_sub_one_div :
    Tendsto (fun v : ℝ => (Real.exp v - 1) / v) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hexp : HasDerivAt Real.exp (1 : ℝ) 0 := by
    simpa using (Real.hasDerivAt_exp 0)
  have hs := hexp.tendsto_slope_zero
  convert hs using 1
  funext t
  rw [Real.exp_zero, zero_add, smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm]

private lemma tendsto_log_sub_self_div_sq' :
    Tendsto (fun x : ℝ => (Real.log (1 + x) / x - 1) / x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
  have hEq : (fun x : ℝ => (Real.log (1 + x) - x) / x ^ 2) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun x : ℝ => (Real.log (1 + x) / x - 1) / x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    field_simp [hx0]
  exact Tendsto.congr' hEq tendsto_log_sub_self_div_sq

theorem p8_1 : p8_1_stmt := by
  unfold p8_1_stmt
  let u : ℝ → ℝ := fun x => Real.log (1 + x) / x
  have hu_lim : Tendsto u (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := tendsto_log_one_add_div8
  have hlog2 := tendsto_log_sub_self_div_sq'
  have hpos_ev : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), -1 < x := by
    have hIoi : Set.Ioi (-1 : ℝ) ∈ 𝓝 (0 : ℝ) :=
      Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    exact Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ)) hIoi
  have hu_ne : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), u x - 1 ≠ 0 := by
    filter_upwards [hpos_ev, self_mem_nhdsWithin] with x hxgt hxne
    have hx0 : x ≠ 0 := by simpa using hxne
    have hxplus : 0 < 1 + x := by linarith
    have hxplus_ne : 1 + x ≠ 1 := by
      intro h
      apply hx0
      linarith
    have hlt : Real.log (1 + x) < x := by
      have h := Real.log_lt_sub_one_of_pos hxplus hxplus_ne
      linarith
    have hnum : Real.log (1 + x) - x ≠ 0 := sub_ne_zero.mpr (ne_of_lt hlt)
    have hu_eq : u x - 1 = (Real.log (1 + x) - x) / x := by
      unfold u
      field_simp [hx0]
    rw [hu_eq]
    exact div_ne_zero hnum hxne
  have hv_lim : Tendsto (fun x : ℝ => u x - 1) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := hu_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h
  have hv_punct : Tendsto (fun x : ℝ => u x - 1) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hv_lim, hu_ne⟩
  have hratio1 : Tendsto (fun x : ℝ => (Real.exp (u x - 1) - 1) / (u x - 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
    tendsto_exp_sub_one_div.comp hv_punct
  have hratio2 : Tendsto (fun x : ℝ => ((Real.exp (u x - 1) - 1) / (u x - 1)) * ((u x - 1) / x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 * (-(1 / 2 : ℝ)))) :=
    hratio1.mul hlog2
  have hratio2' : Tendsto (fun x : ℝ => ((Real.exp (u x - 1) - 1) / (u x - 1)) * ((u x - 1) / x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
    convert hratio2 using 1
    norm_num
  have hfinal_aux : Tendsto (fun x : ℝ => Real.exp 1 *
      (((Real.exp (u x - 1) - 1) / (u x - 1)) * ((u x - 1) / x)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Real.exp 1 * (-(1 / 2 : ℝ)))) :=
    (tendsto_const_nhds (x := Real.exp 1)).mul hratio2'
  have hfinal : Tendsto (fun x : ℝ => Real.exp 1 *
      (((Real.exp (u x - 1) - 1) / (u x - 1)) * ((u x - 1) / x)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(Real.exp 1 / 2))) := by
    convert hfinal_aux using 2
    ring
  have hEqExpr : (fun x : ℝ => Real.exp 1 *
      (((Real.exp (u x - 1) - 1) / (u x - 1)) * ((u x - 1) / x))) =ᶠ[𝓝[≠] (0 : ℝ)] expr8_1 := by
    filter_upwards [hpos_ev, self_mem_nhdsWithin, hu_ne] with x hxgt hxne hune
    have hx0 : x ≠ 0 := by simpa using hxne
    have hxplus : 0 < 1 + x := by linarith
    unfold expr8_1
    have hr : Real.rpow (1 + x) (1 / x) = Real.exp (u x) := by
      have h : Real.rpow (1 + x) (1 / x) =
          Real.exp (Real.log (1 + x) * (1 / x)) := by
        exact Real.rpow_def_of_pos hxplus (1 / x)
      rw [h]
      unfold u
      congr 1
      ring
    rw [hr]
    have h_exp_split : Real.exp (u x) - Real.exp 1 =
        Real.exp 1 * (Real.exp (u x - 1) - 1) := by
      have h := Real.exp_add (1 : ℝ) (u x - 1)
      rw [show (1 : ℝ) + (u x - 1) = u x by ring] at h
      rw [h]
      ring
    rw [h_exp_split]
    field_simp [hx0, hune]
  exact Tendsto.congr' hEqExpr hfinal

theorem p8_2 : p8_2_stmt := by
  unfold p8_2_stmt
  have hcos : Tendsto (fun x : ℝ => 1 + Real.cos x) (𝓝[≠] (0 : ℝ)) (𝓝 (2 : ℝ)) := by
    have hcont : Continuous (fun x : ℝ => 1 + Real.cos x) := by fun_prop
    have h := (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    convert h using 1
    norm_num
  have hB : Tendsto (fun x : ℝ => ((1 + Real.cos x) * Real.log (1 + x)) / x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (2 : ℝ)) := by
    have hprod := hcos.mul tendsto_log_one_add_div8
    have hprod2 : Tendsto (fun x : ℝ => (1 + Real.cos x) * (Real.log (1 + x) / x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (2 * 1)) := hprod
    have hEq : (fun x : ℝ => (1 + Real.cos x) * (Real.log (1 + x) / x)) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun x : ℝ => ((1 + Real.cos x) * Real.log (1 + x)) / x) := by
      filter_upwards with x
      ring
    exact Tendsto.congr' hEq (by simpa using hprod2)
  have hxcos : Tendsto (fun x : ℝ => x * Real.cos (1 / x)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have habs : Tendsto (fun x : ℝ => |x|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h := (continuous_abs.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa using h
    have hnegabs : Tendsto (fun x : ℝ => -|x|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using habs.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hnegabs habs ?_ ?_
    · intro x
      have hb : |x * Real.cos (1 / x)| ≤ |x| := by
        rw [abs_mul]
        have h1 := Real.abs_cos_le_one (1 / x)
        nlinarith [abs_nonneg x]
      exact (abs_le.mp hb).1
    · intro x
      have hb : |x * Real.cos (1 / x)| ≤ |x| := by
        rw [abs_mul]
        have h1 := Real.abs_cos_le_one (1 / x)
        nlinarith [abs_nonneg x]
      exact (abs_le.mp hb).2
  have hA : Tendsto (fun x : ℝ => (3 * Real.sin x + x ^ 2 * Real.cos (1 / x)) / x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (3 : ℝ)) := by
    have h3sin : Tendsto (fun x : ℝ => 3 * (Real.sin x / x)) (𝓝[≠] (0 : ℝ))
        (𝓝 (3 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (3 : ℝ))).mul Real.tendsto_sin_div_nhdsNE_zero
      simpa using h
    have hsum := h3sin.add hxcos
    have hsum' : Tendsto (fun x : ℝ => 3 * (Real.sin x / x) + x * Real.cos (1 / x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (3 : ℝ)) := by simpa using hsum
    have hEq : (fun x : ℝ => 3 * (Real.sin x / x) + x * Real.cos (1 / x)) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun x : ℝ => (3 * Real.sin x + x ^ 2 * Real.cos (1 / x)) / x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx
      field_simp [hx0]
    exact Tendsto.congr' hEq hsum'
  have hratio : Tendsto (fun x : ℝ => ((3 * Real.sin x + x ^ 2 * Real.cos (1 / x)) / x) /
      (((1 + Real.cos x) * Real.log (1 + x)) / x)) (𝓝[≠] (0 : ℝ)) (𝓝 ((3 : ℝ) / 2)) :=
    hA.div hB (by norm_num : (2 : ℝ) ≠ 0)
  have hEqExpr : (fun x : ℝ => ((3 * Real.sin x + x ^ 2 * Real.cos (1 / x)) / x) /
      (((1 + Real.cos x) * Real.log (1 + x)) / x)) =ᶠ[𝓝[≠] (0 : ℝ)] expr8_2 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    unfold expr8_2
    field_simp [hx0]
  exact Tendsto.congr' hEqExpr hratio

theorem p8 : p8_stmt := by
  unfold p8_stmt
  exact ⟨p8_1, p8_2⟩

end

end awesome_exams.ma117.final.y2021_fall.p8
