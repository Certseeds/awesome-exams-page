module

public import awesome_exams.ma117.final.y2023_fall.p7.statement
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2023_fall.p7

open Filter MeasureTheory Set
open scoped Topology Interval

public section

theorem p7_1 : p7_1_stmt := by
  unfold p7_1_stmt
  let F : ℝ → ℝ := fun x => Real.sin x ^ 3 / 3 - Real.sin x ^ 5 / 5
  have hderiv : ∀ x : ℝ, HasDerivAt F (integrand7_1 x) x := by
    intro x
    have h3 : HasDerivAt (fun y : ℝ => Real.sin y ^ 3 / 3)
        (3 * Real.sin x ^ (3 - 1) * Real.cos x / 3) x :=
      (Real.hasDerivAt_sin x).pow 3 |>.div_const 3
    have h5 : HasDerivAt (fun y : ℝ => Real.sin y ^ 5 / 5)
        (5 * Real.sin x ^ (5 - 1) * Real.cos x / 5) x :=
      (Real.hasDerivAt_sin x).pow 5 |>.div_const 5
    have h := h3.sub h5
    convert h using 1
    unfold integrand7_1
    have hsq : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    have hcos2 : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith
    norm_num
    rw [show Real.cos x ^ 3 = Real.cos x * Real.cos x ^ 2 by ring]
    rw [hcos2]
    ring
  have hint : IntervalIntegrable integrand7_1 volume (0 : ℝ) (Real.pi / 2) := by
    have hcont : Continuous integrand7_1 := by
      unfold integrand7_1
      fun_prop
    exact hcont.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := F) (f' := integrand7_1)
    (fun x _ => hderiv x) hint
  rw [hFTC]
  simp [F]
  norm_num

theorem p7_2 : p7_2_stmt := by
  unfold p7_2_stmt
  let F : ℝ → ℝ := fun x => -((Real.log x + 1) / x)
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt F (integrand7_2 x) x := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    have hlog := (Real.hasDerivAt_log hxne).add_const (1 : ℝ)
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
    have hg := hlog.div hid hxne
    have hF := hg.neg
    convert hF using 1
    unfold integrand7_2
    field_simp [hxne]
    ring
  have heq : (fun r : ℝ => ∫ x in (1 : ℝ)..r, integrand7_2 x) =ᶠ[atTop]
      (fun r : ℝ => F r - F 1) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have hcont : ContinuousOn integrand7_2 (Set.uIcc (1 : ℝ) r) := by
      rw [uIcc_of_le hr]
      intro x hx
      have hxne : x ≠ 0 := by linarith [hx.1]
      have hlogc : ContinuousAt Real.log x := Real.continuousAt_log hxne
      have hden : ContinuousAt (fun y : ℝ => y ^ 2) x := by fun_prop
      have hden_ne : (fun y : ℝ => y ^ 2) x ≠ 0 := by simp [hxne]
      have hdiv := hlogc.div hden hden_ne
      convert hdiv.continuousWithinAt using 1
      funext y
      simp [integrand7_2]
    have hint : IntervalIntegrable integrand7_2 volume (1 : ℝ) r :=
      hcont.intervalIntegrable
    have hderiv_uIcc : ∀ x ∈ Set.uIcc (1 : ℝ) r, HasDerivAt F (integrand7_2 x) x := by
      intro x hx
      have hx' : x ∈ Set.Icc (1 : ℝ) r := by simpa [uIcc_of_le hr] using hx
      exact hderiv x (by linarith [hx'.1])
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_uIcc hint
  have hlogdiv : Tendsto (fun r : ℝ => Real.log r / r) atTop (𝓝 (0 : ℝ)) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hinv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hFr : Tendsto (fun r : ℝ => F r) atTop (𝓝 (0 : ℝ)) := by
    have h := (hlogdiv.add hinv).neg
    convert h using 1
    · funext r
      simp [F, div_eq_mul_inv]
      ring
    · norm_num
  have hF1 : F 1 = -1 := by
    simp [F]
  have hlim : Tendsto (fun r : ℝ => F r - F 1) atTop (𝓝 (1 : ℝ)) := by
    have h := hFr.sub_const (F 1)
    simpa [hF1] using h
  refine hlim.congr' ?_
  filter_upwards [heq] with r hr
  exact hr.symm

theorem p7_3 : p7_3_stmt := by
  unfold p7_3_stmt
  intro x hx
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have h := hasDerivAt_pow 2 x
    convert h using 1
    norm_num
  have hpoly : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by
    have h := hsq.add_const 1
    convert h using 1
  have hlog1 : HasDerivAt (fun y : ℝ => Real.log (y ^ 2 + 1))
      ((2 * x) / (x ^ 2 + 1)) x := by
    have h := hpoly.log (by positivity : x ^ 2 + 1 ≠ 0)
    simpa using h
  have harctan : HasDerivAt (fun y : ℝ => Real.arctan y) (1 / (1 + x ^ 2)) x :=
    Real.hasDerivAt_arctan x
  have hinner : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
    have h := (hasDerivAt_id' x).sub_const 1
    convert h using 1
  have hlog_shift : HasDerivAt (fun y : ℝ => Real.log (y - 1)) (1 / (x - 1)) x := by
    have h := hinner.log hx1
    simpa using h
  have hlogabs : HasDerivAt (fun y : ℝ => Real.log |y - 1|) (1 / (x - 1)) x := by
    convert hlog_shift using 1
    funext y
    exact Real.log_abs (y - 1)
  have hlog3 : HasDerivAt (fun y : ℝ => 2 * Real.log |y - 1|)
      (2 * (1 / (x - 1))) x :=
    hlogabs.const_mul 2
  have h2const : HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 x := hasDerivAt_const x 2
  have hdiv4 : HasDerivAt (fun y : ℝ => 2 / (y - 1))
      ((0 * (x - 1) - 2 * 1) / (x - 1) ^ 2) x := by
    have h := h2const.div hinner hx1
    convert h using 1
  have hsum1 := hlog1.add harctan
  have hsum2 := hsum1.sub hlog3
  have h := hsum2.sub hdiv4
  convert h using 1
  · funext y
    simp [antideriv7_3]
  · unfold integrand7_3
    simp only [one_div]
    field_simp [hx1]
    ring

private lemma one_add_sin_pos_of_abs_le {x : ℝ} (hx : |x| ≤ Real.pi / 4) :
    0 < 1 + Real.sin x := by
  have hsin_abs : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
  have hsin_ge : -|x| ≤ Real.sin x := by
    have h1 : -|Real.sin x| ≤ Real.sin x := neg_abs_le _
    have h2 : -|x| ≤ -|Real.sin x| := neg_le_neg hsin_abs
    linarith
  have hpi : Real.pi / 4 < 1 := by
    have := Real.pi_lt_four
    linarith
  have hx' : -Real.pi / 4 ≤ -|x| := by linarith
  linarith

private lemma sin_bounds_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    -1 < Real.sin x ∧ Real.sin x < 1 := by
  have hx0 : 0 ≤ x := hx.1
  have hxle : x ≤ Real.pi / 4 := hx.2
  have hpi : Real.pi / 4 < 1 := by
    have := Real.pi_lt_four
    linarith
  constructor
  · have hsin_abs : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
    have hxabs : |x| ≤ Real.pi / 4 := by
      rw [abs_le]
      constructor <;> linarith
    have hsin_ge : -|x| ≤ Real.sin x := by
      have h1 : -|Real.sin x| ≤ Real.sin x := neg_abs_le _
      have h2 : -|x| ≤ -|Real.sin x| := neg_le_neg hsin_abs
      linarith
    linarith [abs_nonneg x]
  · have hsin_le : Real.sin x ≤ x := Real.sin_le hx0
    linarith

private lemma cos_pos_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    0 < Real.cos x := by
  have hx0 : 0 ≤ x := hx.1
  have hxle : x ≤ Real.pi / 4 := hx.2
  apply Real.cos_pos_of_mem_Ioo
  have hpi := Real.pi_pos
  constructor <;> linarith

private lemma cont_integrand_on_Icc :
    ContinuousOn integrand7_4 (Set.Icc (-Real.pi / 4 : ℝ) (Real.pi / 4)) := by
  intro x hx
  have hx1 : -Real.pi / 4 ≤ x := hx.1
  have hx2 : x ≤ Real.pi / 4 := hx.2
  have hxabs : |x| ≤ Real.pi / 4 := by
    rw [abs_le]
    constructor <;> linarith
  have hden : 1 + Real.sin x ≠ 0 := (one_add_sin_pos_of_abs_le hxabs).ne'
  have hnum : ContinuousAt (fun y : ℝ => |y|) x := by fun_prop
  have hdencont : ContinuousAt (fun y : ℝ => 1 + Real.sin y) x := by fun_prop
  have hdiv := hnum.div hdencont hden
  convert hdiv.continuousWithinAt using 1
  funext y
  simp [integrand7_4]

private lemma cont_f1_on_Icc :
    ContinuousOn (fun u : ℝ => u / (1 - Real.sin u)) (Set.Icc (0 : ℝ) (Real.pi / 4)) := by
  have hnum : ContinuousOn (fun u : ℝ => u) (Set.Icc (0 : ℝ) (Real.pi / 4)) := by fun_prop
  have hden : ContinuousOn (fun u : ℝ => 1 - Real.sin u)
      (Set.Icc (0 : ℝ) (Real.pi / 4)) := by fun_prop
  refine hnum.div hden ?_
  intro x hx
  have hb := sin_bounds_of_mem_Icc hx
  linarith [hb.2]

private lemma cont_f2_on_Icc :
    ContinuousOn (fun u : ℝ => u / (1 + Real.sin u)) (Set.Icc (0 : ℝ) (Real.pi / 4)) := by
  have hnum : ContinuousOn (fun u : ℝ => u) (Set.Icc (0 : ℝ) (Real.pi / 4)) := by fun_prop
  have hden : ContinuousOn (fun u : ℝ => 1 + Real.sin u)
      (Set.Icc (0 : ℝ) (Real.pi / 4)) := by fun_prop
  refine hnum.div hden ?_
  intro x hx
  have hb := sin_bounds_of_mem_Icc hx
  linarith [hb.1]

private lemma integrand7_4_left_eq :
    (∫ x in (-Real.pi / 4)..0, integrand7_4 x) =
      ∫ u in (0 : ℝ)..(Real.pi / 4), u / (1 - Real.sin u) := by
  have hle1 : (-Real.pi / 4 : ℝ) ≤ 0 := by linarith [Real.pi_pos]
  have hL_congr : (∫ x in (-Real.pi / 4)..0, integrand7_4 x) =
      ∫ x in (-Real.pi / 4)..0, (fun u : ℝ => u / (1 - Real.sin u)) (-x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Set.Icc (-Real.pi / 4) (0 : ℝ) := by
      rwa [uIcc_of_le hle1] at hx
    have hxle : x ≤ 0 := hx'.2
    unfold integrand7_4
    rw [abs_of_nonpos hxle]
    change -x / (1 + Real.sin x) = (-x) / (1 - Real.sin (-x))
    rw [Real.sin_neg]
    simp
  have hL_sub := intervalIntegral.integral_comp_neg (a := (-Real.pi / 4)) (b := (0 : ℝ))
    (f := fun u : ℝ => u / (1 - Real.sin u))
  rw [hL_congr]
  rw [neg_zero] at hL_sub
  have hend : -(-Real.pi / 4) = Real.pi / 4 := by ring
  rw [hend] at hL_sub
  exact hL_sub

private lemma integrand7_4_right_eq :
    (∫ x in (0 : ℝ)..(Real.pi / 4), integrand7_4 x) =
      ∫ u in (0 : ℝ)..(Real.pi / 4), u / (1 + Real.sin u) := by
  have hle2 : (0 : ℝ) ≤ Real.pi / 4 := by linarith [Real.pi_pos]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := by
    rwa [uIcc_of_le hle2] at hx
  have hxge : 0 ≤ x := hx'.1
  unfold integrand7_4
  rw [abs_of_nonneg hxge]

private lemma integrand7_4_split :
    (∫ x in (-Real.pi / 4)..(Real.pi / 4), integrand7_4 x) =
      ∫ u in (0 : ℝ)..(Real.pi / 4), 2 * u / Real.cos u ^ 2 := by
  have hle1 : (-Real.pi / 4 : ℝ) ≤ 0 := by linarith [Real.pi_pos]
  have hle2 : (0 : ℝ) ≤ Real.pi / 4 := by linarith [Real.pi_pos]
  have hIntLeft : IntervalIntegrable integrand7_4 volume (-Real.pi / 4) 0 := by
    have hcont : ContinuousOn integrand7_4 (Set.uIcc (-Real.pi / 4) (0 : ℝ)) := by
      rw [uIcc_of_le hle1]
      exact cont_integrand_on_Icc.mono (by
        intro y hy
        exact ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩)
    exact hcont.intervalIntegrable
  have hIntRight : IntervalIntegrable integrand7_4 volume (0 : ℝ) (Real.pi / 4) := by
    have hcont : ContinuousOn integrand7_4 (Set.uIcc (0 : ℝ) (Real.pi / 4)) := by
      rw [uIcc_of_le hle2]
      exact cont_integrand_on_Icc.mono (by
        intro y hy
        exact ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩)
    exact hcont.intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hIntLeft hIntRight
  have hIntF1 : IntervalIntegrable (fun u : ℝ => u / (1 - Real.sin u))
      volume (0 : ℝ) (Real.pi / 4) := by
    have hcont : ContinuousOn (fun u : ℝ => u / (1 - Real.sin u))
        (Set.uIcc (0 : ℝ) (Real.pi / 4)) := by
      rw [uIcc_of_le hle2]
      exact cont_f1_on_Icc
    exact hcont.intervalIntegrable
  have hIntF2 : IntervalIntegrable (fun u : ℝ => u / (1 + Real.sin u))
      volume (0 : ℝ) (Real.pi / 4) := by
    have hcont : ContinuousOn (fun u : ℝ => u / (1 + Real.sin u))
        (Set.uIcc (0 : ℝ) (Real.pi / 4)) := by
      rw [uIcc_of_le hle2]
      exact cont_f2_on_Icc
    exact hcont.intervalIntegrable
  have hsum_eq : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
      u / (1 - Real.sin u) + u / (1 + Real.sin u) = 2 * u / Real.cos u ^ 2 := by
    intro u hu
    have hu' : u ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := by
      rwa [uIcc_of_le hle2] at hu
    have hb := sin_bounds_of_mem_Icc hu'
    have h1 : 1 - Real.sin u ≠ 0 := by linarith [hb.2]
    have h2 : 1 + Real.sin u ≠ 0 := by linarith [hb.1]
    have hprod : (1 - Real.sin u) * (1 + Real.sin u) = Real.cos u ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq u]
    rw [← hprod]
    field_simp [h1, h2]
    ring
  have hcongr : (∫ u in (0 : ℝ)..(Real.pi / 4),
        (u / (1 - Real.sin u) + u / (1 + Real.sin u))) =
      ∫ u in (0 : ℝ)..(Real.pi / 4), 2 * u / Real.cos u ^ 2 :=
    intervalIntegral.integral_congr hsum_eq
  calc
    (∫ x in (-Real.pi / 4)..(Real.pi / 4), integrand7_4 x)
        = (∫ x in (-Real.pi / 4)..0, integrand7_4 x) +
            ∫ x in (0 : ℝ)..(Real.pi / 4), integrand7_4 x := hsplit.symm
    _ = (∫ u in (0 : ℝ)..(Real.pi / 4), u / (1 - Real.sin u)) +
            ∫ u in (0 : ℝ)..(Real.pi / 4), u / (1 + Real.sin u) := by
          rw [integrand7_4_left_eq, integrand7_4_right_eq]
    _ = ∫ u in (0 : ℝ)..(Real.pi / 4),
          (u / (1 - Real.sin u) + u / (1 + Real.sin u)) :=
        (intervalIntegral.integral_add hIntF1 hIntF2).symm
    _ = ∫ u in (0 : ℝ)..(Real.pi / 4), 2 * u / Real.cos u ^ 2 := hcongr

private lemma G_hasDerivAt {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    HasDerivAt (fun u : ℝ => 2 * u * Real.tan u + 2 * Real.log (Real.cos u))
      (2 * x / Real.cos x ^ 2) x := by
  have hc := cos_pos_of_mem_Icc hx
  have hc0 : Real.cos x ≠ 0 := hc.ne'
  have hlin : HasDerivAt (fun u : ℝ => 2 * u) 2 x := by
    have h := (hasDerivAt_id' x).const_mul 2
    convert h using 1
    norm_num
  have htan : HasDerivAt (fun u : ℝ => Real.tan u) (1 / Real.cos x ^ 2) x :=
    Real.hasDerivAt_tan hc0
  have hprod := hlin.mul htan
  have hcosd : HasDerivAt (fun u : ℝ => Real.cos u) (-Real.sin x) x :=
    Real.hasDerivAt_cos x
  have hlog := hcosd.log hc0
  have h2log := hlog.const_mul 2
  have hsum := hprod.add h2log
  convert hsum using 1
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc0]
  ring

private lemma G_eval_pi_div_four :
    2 * (Real.pi / 4) * Real.tan (Real.pi / 4) + 2 * Real.log (Real.cos (Real.pi / 4)) =
      Real.pi / 2 - Real.log 2 := by
  rw [Real.tan_pi_div_four, Real.cos_pi_div_four]
  have hlog : Real.log (√2 / 2) = -Real.log 2 / 2 := by
    rw [Real.log_div]
    · rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    · exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    · norm_num
  rw [hlog]
  ring

private lemma G_eval_zero :
    2 * (0 : ℝ) * Real.tan 0 + 2 * Real.log (Real.cos 0) = 0 := by
  simp

private lemma integral_fcomb :
    (∫ u in (0 : ℝ)..(Real.pi / 4), 2 * u / Real.cos u ^ 2) =
      Real.pi / 2 - Real.log 2 := by
  let G : ℝ → ℝ := fun u => 2 * u * Real.tan u + 2 * Real.log (Real.cos u)
  have hle : (0 : ℝ) ≤ Real.pi / 4 := by linarith [Real.pi_pos]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
      HasDerivAt G (2 * x / Real.cos x ^ 2) x := by
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := by
      simpa [uIcc_of_le hle] using hx
    exact G_hasDerivAt hx'
  have hcont : ContinuousOn (fun u : ℝ => 2 * u / Real.cos u ^ 2)
      (Set.uIcc (0 : ℝ) (Real.pi / 4)) := by
    have hnum : ContinuousOn (fun u : ℝ => 2 * u) (Set.Icc (0 : ℝ) (Real.pi / 4)) := by
      fun_prop
    have hden : ContinuousOn (fun u : ℝ => Real.cos u ^ 2)
        (Set.Icc (0 : ℝ) (Real.pi / 4)) := by fun_prop
    have hdiv : ContinuousOn (fun u : ℝ => 2 * u / Real.cos u ^ 2)
        (Set.Icc (0 : ℝ) (Real.pi / 4)) := by
      refine hnum.div hden ?_
      intro x hx
      have hc := cos_pos_of_mem_Icc hx
      positivity
    simpa [uIcc_of_le hle] using hdiv
  have hint : IntervalIntegrable (fun u : ℝ => 2 * u / Real.cos u ^ 2)
      volume (0 : ℝ) (Real.pi / 4) :=
    hcont.intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  have hGpi : G (Real.pi / 4) = Real.pi / 2 - Real.log 2 := G_eval_pi_div_four
  have hG0 : G 0 = 0 := G_eval_zero
  rw [hGpi, hG0]
  ring

theorem p7_4 : p7_4_stmt := by
  unfold p7_4_stmt
  exact integrand7_4_split.trans integral_fcomb

theorem p7 : p7_stmt := by
  unfold p7_stmt
  exact ⟨p7_1, p7_2, p7_3, p7_4⟩

end

end awesome_exams.ma117.final.y2023_fall.p7
