module

public import awesome_exams.ma101a.final.y2023_fall.p7.statement
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2023_fall.p7

open MeasureTheory Filter Set
open scoped Topology Interval

public section

/-! # 第 7 题解答 -/

lemma p7_1_proof :
    ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1) →
      (∫ x in (0 : ℝ)..1, f x = f 1 - 1) →
      (∫ x in (0 : ℝ)..1, x * deriv f x = 1) := by
  intro f hf hfint
  have hcont : ContinuousOn f (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hf.continuousOn
  have hdiffOn : DifferentiableOn ℝ f (Set.Icc (0 : ℝ) 1) :=
    hf.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hderivWithin_cont : ContinuousOn (derivWithin f (Set.Icc (0 : ℝ) 1))
      (Set.Icc (0 : ℝ) 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
      (by simp : (1 : WithTop ℕ∞) ≤ 1)
  have hderivAt : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (deriv f x) x := by
    intro x hx
    exact (hdiffOn.differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
  have hIntDeriv : IntervalIntegrable (deriv f) volume (0 : ℝ) 1 := by
    have hIntW : IntervalIntegrable (derivWithin f (Set.Icc (0 : ℝ) 1)) volume (0 : ℝ) 1 :=
      hderivWithin_cont.intervalIntegrable_of_Icc (μ := volume) (by norm_num)
    refine hIntW.congr_ae ?_
    simp only [show (0 : ℝ) ≤ 1 by norm_num, uIoc_of_le]
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hu : ContinuousOn (fun x : ℝ => x) (Set.uIcc (0 : ℝ) 1) :=
    continuous_id.continuousOn
  have hv : ContinuousOn f (Set.uIcc (0 : ℝ) 1) := hcont
  have huu' : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (fun y : ℝ => y) (1 : ℝ) x := by
    intro x hx
    exact hasDerivAt_id x
  have hvv' : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt f (deriv f x) x := by
    intro x hx
    rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact hderivAt x hx
  have hu' : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (0 : ℝ) 1 :=
    intervalIntegrable_const
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := fun x : ℝ => x) (v := f)
    (u' := fun _ : ℝ => (1 : ℝ)) (v' := deriv f)
    hu hv huu' hvv' hu' hIntDeriv
  -- simplify hibp
  have hL : (∫ x in (0 : ℝ)..1, x * deriv f x)
      = f 1 - ∫ x in (0 : ℝ)..1, f x := by
    simpa using hibp
  rw [hL, hfint]
  ring


private lemma ae_deriv_eq_derivWithin {f : ℝ → ℝ} :
    ∀ᵐ x : ℝ ∂volume, x ∈ Ι (0 : ℝ) 1 →
      deriv f x = derivWithin f (Set.Icc (0 : ℝ) 1) x := by
  rw [ae_iff]
  refine measure_mono_null ?_ (MeasureTheory.measure_singleton (1 : ℝ))
  intro x hx
  simp only [Set.mem_ofPred_eq, not_imp] at hx
  rcases hx with ⟨hxI, hxne⟩
  rw [show Ι (0 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 from uIoc_of_le (by norm_num)] at hxI
  by_contra hx1
  have hxioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxI.1, lt_of_le_of_ne hxI.2 hx1⟩
  have heq : derivWithin f (Set.Icc (0 : ℝ) 1) x = deriv f x :=
    derivWithin_of_mem_nhds (Icc_mem_nhds hxioo.1 hxioo.2)
  exact hxne heq.symm

lemma p7_2_proof :
    ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1) →
      (∫ x in (0 : ℝ)..1, f x = f 1 - 1) →
      ∃ x ∈ Set.Ioo (0 : ℝ) 1, deriv f x = 1 / x := by
  intro f hf hfint
  have hp71 := p7_1_proof f hf hfint
  have hderivWithin_cont : ContinuousOn (derivWithin f (Set.Icc (0 : ℝ) 1))
      (Set.Icc (0 : ℝ) 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
      (by simp : (1 : WithTop ℕ∞) ≤ 1)
  let gW : ℝ → ℝ := fun x => x * derivWithin f (Set.Icc (0 : ℝ) 1) x - 1
  have hx_cont : ContinuousOn (fun x : ℝ => x) (Set.Icc (0 : ℝ) 1) :=
    continuous_id.continuousOn
  have hprodW_cont : ContinuousOn (fun x : ℝ => x * derivWithin f (Set.Icc (0 : ℝ) 1) x)
      (Set.Icc (0 : ℝ) 1) := hx_cont.mul hderivWithin_cont
  have hgW_cont : ContinuousOn gW (Set.Icc (0 : ℝ) 1) := by
    have hconst : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const
    have hsub := hprodW_cont.sub hconst
    convert hsub using 1
  have hgW_zero : gW 0 = -1 := by
    dsimp [gW]
    ring
  have hIntProdW : IntervalIntegrable (fun x : ℝ => x * derivWithin f (Set.Icc (0 : ℝ) 1) x)
      volume (0 : ℝ) 1 :=
    hprodW_cont.intervalIntegrable_of_Icc (μ := volume) (by norm_num)
  have hIntEqDeriv : (∫ x in (0 : ℝ)..1, x * deriv f x)
      = ∫ x in (0 : ℝ)..1, x * derivWithin f (Set.Icc (0 : ℝ) 1) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_deriv_eq_derivWithin] with x hx hmem
    rw [hx hmem]
  have hIntG : ∫ x in (0 : ℝ)..1, gW x = 0 := by
    have hIntConst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (0 : ℝ) 1 :=
      intervalIntegrable_const
    have hsub := intervalIntegral.integral_sub hIntProdW hIntConst
    have h1 : ∫ x in (0 : ℝ)..1, gW x
        = (∫ x in (0 : ℝ)..1, x * derivWithin f (Set.Icc (0 : ℝ) 1) x)
          - ∫ x in (0 : ℝ)..1, (1 : ℝ) := by
      simpa [gW] using hsub
    rw [h1, ← hIntEqDeriv, hp71]
    simp
  by_contra hno
  push Not at hno
  have hnoW : ∀ x ∈ Set.Ioo (0 : ℝ) 1, gW x ≠ 0 := by
    intro x hx hg0
    have hderivW : derivWithin f (Set.Icc (0 : ℝ) 1) x = deriv f x :=
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    have hxne : x ≠ 0 := ne_of_gt hx.1
    have hprod : x * deriv f x = 1 := by
      dsimp [gW] at hg0
      rw [hderivW] at hg0
      linarith
    have hderiv1 : deriv f x = 1 / x := by
      rw [eq_div_iff hxne, mul_comm]
      exact hprod
    exact hno x hx hderiv1
  have hgW_neg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, gW x < 0 := by
    intro x hx
    by_contra hge
    have hne : gW x ≠ 0 := hnoW x hx
    have hpos : 0 < gW x := (lt_or_gt_of_ne hne).resolve_left hge
    have hcont_sub : ContinuousOn gW (Set.Icc (0 : ℝ) x) :=
      hgW_cont.mono (by
        intro y hy
        exact ⟨hy.1, le_trans hy.2 (le_of_lt hx.2)⟩)
    have hmem : (0 : ℝ) ∈ Set.Ioo (gW 0) (gW x) := by
      constructor
      · rw [hgW_zero]
        linarith
      · exact hpos
    obtain ⟨c, hc, hc0⟩ := (intermediate_value_Ioo hx.1.le hcont_sub) hmem
    have hcIoo1 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc.1, lt_trans hc.2 hx.2⟩
    exact (hnoW c hcIoo1) hc0
  have hgW_one_le : gW 1 ≤ 0 := by
    by_contra hle
    have hpos : 0 < gW 1 := lt_of_not_ge hle
    have hhalf := hgW_neg (1 / 2) ⟨by norm_num, by norm_num⟩
    have hcont_sub : ContinuousOn gW (Set.Icc ((1 / 2 : ℝ)) 1) :=
      hgW_cont.mono (by
        intro y hy
        constructor <;> linarith [hy.1, hy.2])
    have hmem : (0 : ℝ) ∈ Set.Ioo (gW (1 / 2)) (gW 1) := ⟨hhalf, hpos⟩
    obtain ⟨c, hc, hc0⟩ :=
      (intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1) hcont_sub) hmem
    have hcIoo1 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩
    have hneg := hgW_neg c hcIoo1
    rw [hc0] at hneg
    linarith
  have hp_cont : ContinuousOn (fun x : ℝ => -gW x) (Set.Icc (0 : ℝ) 1) :=
    hgW_cont.neg
  have hp_nonneg : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ -gW x := by
    intro x hx
    rcases hx.2.eq_or_lt with hx1 | hx1
    · rw [hx1]
      linarith
    · have hxioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx1⟩
      have := hgW_neg x hxioo
      linarith
  have hp_pos : ∃ c ∈ Set.Icc (0 : ℝ) 1, 0 < -gW c := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have := hgW_neg (1 / 2) ⟨by norm_num, by norm_num⟩
    linarith
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1, -gW x :=
    intervalIntegral.integral_pos (by norm_num) hp_cont hp_nonneg hp_pos
  have hint_neg : ∫ x in (0 : ℝ)..1, -gW x = 0 := by
    rw [intervalIntegral.integral_neg, hIntG]
    ring
  linarith

theorem p7_1 : p7_1_stmt := p7_1_proof

theorem p7_2 : p7_2_stmt := p7_2_proof

theorem p7 : p7_stmt := ⟨p7_1, p7_2⟩

end

end awesome_exams.ma101a.final.y2023_fall.p7
