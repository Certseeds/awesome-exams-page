module

public import awesome_exams.ma117.final.y2022_fall.p1_3.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p1_3

open Filter
open scoped Topology

public section

private noncomputable def phi1_3 (t : ℝ) : ℝ :=
  (1 + t + t ^ 2) / (1 + t - 2 * t ^ 2)

private lemma tendsto_phi1_3_zero : Tendsto phi1_3 (𝓝 0) (𝓝 1) := by
  have hcont : ContinuousAt phi1_3 0 := by
    unfold phi1_3
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num
  have hval : phi1_3 0 = 1 := by norm_num [phi1_3]
  simpa [hval] using hcont.tendsto

private lemma R_eq_phi_inv {x : ℝ} (hx0 : x ≠ 0) (hpos : 0 < x ^ 2 + x - 2) :
    (x ^ 2 + x + 1) / ((x - 1) * (x + 2)) = phi1_3 x⁻¹ := by
  have hsame : (x - 1) * (x + 2) = x ^ 2 + x - 2 := by ring
  have hden : (x - 1) * (x + 2) ≠ 0 := by
    rw [hsame]; exact ne_of_gt hpos
  have hdenphi : 1 + x⁻¹ - 2 * (x⁻¹) ^ 2 ≠ 0 := by
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
    have heq : 1 + x⁻¹ - 2 * (x⁻¹) ^ 2 = (x ^ 2 + x - 2) / x ^ 2 := by
      field_simp [hx0]
    rw [heq]
    exact div_ne_zero (ne_of_gt hpos) hx2
  unfold phi1_3
  field_simp [hx0, hden, hdenphi]
  ring

private lemma tendsto_R_atTop :
    Tendsto (fun x : ℝ => (x ^ 2 + x + 1) / ((x - 1) * (x + 2))) atTop (𝓝 1) := by
  have hcomp : Tendsto (fun x : ℝ => phi1_3 x⁻¹) atTop (𝓝 1) :=
    tendsto_phi1_3_zero.comp tendsto_inv_atTop_zero
  have hev : (fun x : ℝ => (x ^ 2 + x + 1) / ((x - 1) * (x + 2))) =ᶠ[atTop]
      (fun x : ℝ => phi1_3 x⁻¹) := by
    filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hpos : 0 < x ^ 2 + x - 2 := by nlinarith
    exact R_eq_phi_inv hx0 hpos
  exact hcomp.congr' hev.symm

private lemma tendsto_R_atBot :
    Tendsto (fun x : ℝ => (x ^ 2 + x + 1) / ((x - 1) * (x + 2))) atBot (𝓝 1) := by
  have hcomp : Tendsto (fun x : ℝ => phi1_3 x⁻¹) atBot (𝓝 1) :=
    tendsto_phi1_3_zero.comp tendsto_inv_atBot_zero
  have hev : (fun x : ℝ => (x ^ 2 + x + 1) / ((x - 1) * (x + 2))) =ᶠ[atBot]
      (fun x : ℝ => phi1_3 x⁻¹) := by
    filter_upwards [eventually_lt_atBot (-3 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hpos : 0 < x ^ 2 + x - 2 := by nlinarith
    exact R_eq_phi_inv hx0 hpos
  exact hcomp.congr' hev.symm

private lemma tendsto_exp_inv_atTop :
    Tendsto (fun x : ℝ => Real.exp (1 / x)) atTop (𝓝 1) := by
  have h := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp
    tendsto_inv_atTop_zero
  simpa [Function.comp_def] using h

private lemma tendsto_exp_inv_atBot :
    Tendsto (fun x : ℝ => Real.exp (1 / x)) atBot (𝓝 1) := by
  have h := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp
    tendsto_inv_atBot_zero
  simpa [Function.comp_def] using h

private lemma tendsto_f1_3_atTop :
    Tendsto f1_3 atTop (𝓝 (Real.pi / 4)) := by
  have harctan : Tendsto
      (fun x : ℝ => Real.arctan ((x ^ 2 + x + 1) / ((x - 1) * (x + 2))))
      atTop (𝓝 (Real.pi / 4)) := by
    have h := (Real.continuous_arctan.continuousAt (x := (1 : ℝ))).tendsto.comp
      tendsto_R_atTop
    simpa [Function.comp_def, Real.arctan_one] using h
  have hmul := tendsto_exp_inv_atTop.mul harctan
  unfold f1_3
  simpa using hmul

private lemma tendsto_f1_3_atBot :
    Tendsto f1_3 atBot (𝓝 (Real.pi / 4)) := by
  have harctan : Tendsto
      (fun x : ℝ => Real.arctan ((x ^ 2 + x + 1) / ((x - 1) * (x + 2))))
      atBot (𝓝 (Real.pi / 4)) := by
    have h := (Real.continuous_arctan.continuousAt (x := (1 : ℝ))).tendsto.comp
      tendsto_R_atBot
    simpa [Function.comp_def, Real.arctan_one] using h
  have hmul := tendsto_exp_inv_atBot.mul harctan
  unfold f1_3
  simpa using hmul

private lemma f1_3_atBot_right_zero :
    Tendsto f1_3 (𝓝[>] (0 : ℝ)) atBot := by
  have hexp : Tendsto (fun x : ℝ => Real.exp (1 / x)) (𝓝[>] (0 : ℝ)) atTop := by
    have h := Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero
    simpa [Function.comp_def, one_div] using h
  have hcontR : ContinuousAt
      (fun x : ℝ => (x ^ 2 + x + 1) / ((x - 1) * (x + 2))) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num
  have hR : Tendsto (fun x : ℝ => (x ^ 2 + x + 1) / ((x - 1) * (x + 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
    have h := hcontR.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hval : (0 ^ 2 + 0 + 1) / ((0 - 1) * (0 + 2)) = -(1 / 2 : ℝ) := by norm_num
    simpa [hval] using h
  have harctan : Tendsto
      (fun x : ℝ => Real.arctan ((x ^ 2 + x + 1) / ((x - 1) * (x + 2))))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.arctan (-(1 / 2 : ℝ)))) := by
    have h := (Real.continuous_arctan.continuousAt (x := -(1 / 2 : ℝ))).tendsto.comp hR
    simpa [Function.comp_def] using h
  have hneg : Real.arctan (-(1 / 2 : ℝ)) < 0 := by
    rw [Real.arctan_neg]
    have hpos : 0 < Real.arctan (1 / 2 : ℝ) :=
      Real.arctan_pos.mpr (by norm_num)
    linarith
  have hmul := Filter.Tendsto.atTop_mul_neg hneg hexp harctan
  unfold f1_3
  simpa using hmul

private lemma not_vertical_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    ¬ IsVerticalAsymptoteAt1_3 f1_3 c := by
  have hd : 0 < |c| := abs_pos.mpr hc
  let M : ℝ := Real.exp (2 / |c|) * (Real.pi / 2)
  have hbound : ∀ᶠ x in 𝓝 c, |f1_3 x| ≤ M := by
    have hball : Metric.ball c (|c| / 2) ∈ 𝓝 c :=
      Metric.ball_mem_nhds c (half_pos hd)
    filter_upwards [hball] with x hx
    have hx_lt : |x - c| < |c| / 2 := by
      have hx' : dist x c < |c| / 2 := hx
      simpa [Real.dist_eq] using hx'
    have h_abs_x : |c| / 2 < |x| := by
      have hr : |c| - |x| ≤ |c - x| := abs_sub_abs_le_abs_sub c x
      have hcx : |c - x| = |x - c| := abs_sub_comm c x
      rw [hcx] at hr
      linarith
    have h_abs_x_pos : 0 < |x| := by linarith
    have h_le : 1 / x ≤ 2 / |c| := by
      have h1 : |1 / x| = 1 / |x| := by rw [abs_div, abs_one]
      have h2 : 1 / |x| < 2 / |c| := by
        rw [div_lt_div_iff₀ h_abs_x_pos hd]
        nlinarith [h_abs_x]
      have h3 : 1 / x ≤ |1 / x| := le_abs_self _
      rw [h1] at h3
      linarith
    have hexp : Real.exp (1 / x) ≤ Real.exp (2 / |c|) :=
      Real.exp_le_exp.mpr h_le
    have harctan :
        |Real.arctan ((x ^ 2 + x + 1) / ((x - 1) * (x + 2)))| ≤ Real.pi / 2 := by
      have h := Real.arctan_mem_Ioo ((x ^ 2 + x + 1) / ((x - 1) * (x + 2)))
      exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    unfold f1_3
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp harctan (abs_nonneg _) (Real.exp_pos _).le
  have hboundL : ∀ᶠ x in 𝓝[<] c, |f1_3 x| ≤ M :=
    (nhdsWithin_le_nhds (s := Set.Iio c)) hbound
  have hboundR : ∀ᶠ x in 𝓝[>] c, |f1_3 x| ≤ M :=
    (nhdsWithin_le_nhds (s := Set.Ioi c)) hbound
  have not_top_L : ¬ Tendsto f1_3 (𝓝[<] c) atTop := by
    intro ht
    have hgt : ∀ᶠ x in 𝓝[<] c, M < f1_3 x :=
      ht.eventually (eventually_gt_atTop M)
    have hfalse : ∀ᶠ x in 𝓝[<] c, False := by
      filter_upwards [hboundL, hgt] with x hb hg
      have h1 := (abs_le.mp hb).2
      linarith
    rcases hfalse.exists with ⟨_, hx⟩
    exact hx
  have not_bot_L : ¬ Tendsto f1_3 (𝓝[<] c) atBot := by
    intro ht
    have hlt : ∀ᶠ x in 𝓝[<] c, f1_3 x < -M :=
      ht.eventually (eventually_lt_atBot (-M))
    have hfalse : ∀ᶠ x in 𝓝[<] c, False := by
      filter_upwards [hboundL, hlt] with x hb hl
      have h1 := (abs_le.mp hb).1
      linarith
    rcases hfalse.exists with ⟨_, hx⟩
    exact hx
  have not_top_R : ¬ Tendsto f1_3 (𝓝[>] c) atTop := by
    intro ht
    have hgt : ∀ᶠ x in 𝓝[>] c, M < f1_3 x :=
      ht.eventually (eventually_gt_atTop M)
    have hfalse : ∀ᶠ x in 𝓝[>] c, False := by
      filter_upwards [hboundR, hgt] with x hb hg
      have h1 := (abs_le.mp hb).2
      linarith
    rcases hfalse.exists with ⟨_, hx⟩
    exact hx
  have not_bot_R : ¬ Tendsto f1_3 (𝓝[>] c) atBot := by
    intro ht
    have hlt : ∀ᶠ x in 𝓝[>] c, f1_3 x < -M :=
      ht.eventually (eventually_lt_atBot (-M))
    have hfalse : ∀ᶠ x in 𝓝[>] c, False := by
      filter_upwards [hboundR, hlt] with x hb hl
      have h1 := (abs_le.mp hb).1
      linarith
    rcases hfalse.exists with ⟨_, hx⟩
    exact hx
  intro hV
  unfold IsVerticalAsymptoteAt1_3 at hV
  rcases hV with h | h | h | h
  · exact not_top_L h
  · exact not_bot_L h
  · exact not_top_R h
  · exact not_bot_R h

private lemma slant_of_tendsto_atTop {m b : ℝ}
    (h : Tendsto f1_3 atTop (𝓝 (Real.pi / 4)))
    (hsl : Tendsto (fun x : ℝ => f1_3 x - (m * x + b)) atTop (𝓝 0)) :
    m = 0 ∧ b = Real.pi / 4 := by
  have hlin : Tendsto (fun x : ℝ => m * x + b) atTop (𝓝 (Real.pi / 4)) := by
    have hsub := h.sub hsl
    have hfun : (fun x : ℝ => f1_3 x - (f1_3 x - (m * x + b))) =
        (fun x : ℝ => m * x + b) := by
      funext x; ring
    have hlim : Tendsto (fun x : ℝ => f1_3 x - (f1_3 x - (m * x + b)))
        atTop (𝓝 (Real.pi / 4 - 0)) := hsub
    rw [hfun] at hlim
    simpa using hlim
  have hdiv : Tendsto (fun x : ℝ => (m * x + b) / x) atTop (𝓝 0) :=
    hlin.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have hquot : Tendsto (fun x : ℝ => (m * x + b) / x) atTop (𝓝 m) := by
    have heq : (fun x : ℝ => (m * x + b) / x) =ᶠ[atTop] (fun x : ℝ => m + b / x) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx0 : x ≠ 0 := ne_of_gt hx
      field_simp [hx0]
    have hlim : Tendsto (fun x : ℝ => m + b / x) atTop (𝓝 (m + 0)) :=
      (tendsto_const_nhds (x := m)).add
        ((tendsto_const_nhds (x := b)).div_atTop
          (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
    have hlim' : Tendsto (fun x : ℝ => m + b / x) atTop (𝓝 m) := by
      simpa using hlim
    exact hlim'.congr' heq.symm
  have hm0 : (0 : ℝ) = m := tendsto_nhds_unique hdiv hquot
  have hm : m = 0 := hm0.symm
  have hlin' : Tendsto (fun x : ℝ => b) atTop (𝓝 (Real.pi / 4)) := by
    have hfun : (fun x : ℝ => m * x + b) = fun _ : ℝ => b := by
      funext x
      rw [hm]
      ring
    rw [hfun] at hlin
    exact hlin
  have hb : b = Real.pi / 4 :=
    tendsto_nhds_unique (tendsto_const_nhds (x := b)) hlin'
  exact ⟨hm, hb⟩

private lemma slant_of_tendsto_atBot {m b : ℝ}
    (h : Tendsto f1_3 atBot (𝓝 (Real.pi / 4)))
    (hsl : Tendsto (fun x : ℝ => f1_3 x - (m * x + b)) atBot (𝓝 0)) :
    m = 0 ∧ b = Real.pi / 4 := by
  have hlin : Tendsto (fun x : ℝ => m * x + b) atBot (𝓝 (Real.pi / 4)) := by
    have hsub := h.sub hsl
    have hfun : (fun x : ℝ => f1_3 x - (f1_3 x - (m * x + b))) =
        (fun x : ℝ => m * x + b) := by
      funext x; ring
    have hlim : Tendsto (fun x : ℝ => f1_3 x - (f1_3 x - (m * x + b)))
        atBot (𝓝 (Real.pi / 4 - 0)) := hsub
    rw [hfun] at hlim
    simpa using hlim
  have hdiv : Tendsto (fun x : ℝ => (m * x + b) / x) atBot (𝓝 0) :=
    hlin.div_atBot (tendsto_id : Tendsto (fun x : ℝ => x) atBot atBot)
  have hquot : Tendsto (fun x : ℝ => (m * x + b) / x) atBot (𝓝 m) := by
    have heq : (fun x : ℝ => (m * x + b) / x) =ᶠ[atBot] (fun x : ℝ => m + b / x) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      have hx0 : x ≠ 0 := ne_of_lt hx
      field_simp [hx0]
    have hlim : Tendsto (fun x : ℝ => m + b / x) atBot (𝓝 (m + 0)) :=
      (tendsto_const_nhds (x := m)).add
        ((tendsto_const_nhds (x := b)).div_atBot
          (tendsto_id : Tendsto (fun x : ℝ => x) atBot atBot))
    have hlim' : Tendsto (fun x : ℝ => m + b / x) atBot (𝓝 m) := by
      simpa using hlim
    exact hlim'.congr' heq.symm
  have hm0 : (0 : ℝ) = m := tendsto_nhds_unique hdiv hquot
  have hm : m = 0 := hm0.symm
  have hlin' : Tendsto (fun x : ℝ => b) atBot (𝓝 (Real.pi / 4)) := by
    have hfun : (fun x : ℝ => m * x + b) = fun _ : ℝ => b := by
      funext x
      rw [hm]
      ring
    rw [hfun] at hlin
    exact hlin
  have hb : b = Real.pi / 4 :=
    tendsto_nhds_unique (tendsto_const_nhds (x := b)) hlin'
  exact ⟨hm, hb⟩

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt
  refine ⟨tendsto_f1_3_atTop, tendsto_f1_3_atBot, ?_, ?_⟩
  · intro c
    constructor
    · intro hV
      by_contra hc
      exact not_vertical_of_ne_zero hc hV
    · intro hc
      rw [hc]
      unfold IsVerticalAsymptoteAt1_3
      exact Or.inr (Or.inr (Or.inr f1_3_atBot_right_zero))
  · intro m b
    constructor
    · intro hS
      rcases hS with htop | hbot
      · exact slant_of_tendsto_atTop tendsto_f1_3_atTop htop
      · exact slant_of_tendsto_atBot tendsto_f1_3_atBot hbot
    · rintro ⟨rfl, rfl⟩
      unfold IsSlantAsymptote1_3
      left
      have hsub := tendsto_f1_3_atTop.sub_const (Real.pi / 4)
      have hfun : (fun x : ℝ => f1_3 x - (0 * x + Real.pi / 4)) =
          (fun x : ℝ => f1_3 x - Real.pi / 4) := by
        funext x; ring
      rw [hfun]
      simpa using hsub

end

end awesome_exams.ma117.final.y2022_fall.p1_3
