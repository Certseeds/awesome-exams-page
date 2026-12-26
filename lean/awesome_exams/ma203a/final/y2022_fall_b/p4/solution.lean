module

public import awesome_exams.ma203a.final.y2022_fall_b.p4.statement

import Aesop.Main -- shake: keep
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma203a.final.y2022_fall_b.p4

open MeasureTheory Set Filter
open scoped Topology Interval

@[expose] public section

private lemma arctan_lower {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.arctan x := by
  have hmono : MonotoneOn (fun t : ℝ => Real.arctan t - t / 2) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (Real.continuous_arctan.sub (continuous_id.div_const 2)).continuousOn
    · intro t _
      exact (Real.differentiable_arctan.differentiableAt.sub
        (differentiableAt_id.div_const 2)).differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd : deriv (fun t : ℝ => Real.arctan t - t / 2) t =
          1 / (1 + t ^ 2) - 1 / 2 :=
        ((Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).div_const 2)).deriv
      rw [hd]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]
      nlinarith
  have h := hmono (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) (Set.mem_Icc.mpr ⟨hx0, hx1⟩) hx0
  simpa using h

private lemma arcsin_upper {x : ℝ} (hx0 : 0 < x) (hx12 : x ≤ 1 / 2) :
    Real.arcsin x ≤ 2 * x := by
  have hmono : MonotoneOn (fun t : ℝ => 2 * t - Real.arcsin t) (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2 : ℝ))
    · exact ((continuous_const.mul continuous_id).sub Real.continuous_arcsin).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : t ≠ -1 := by linarith [ht.1]
      have h2 : t ≠ 1 := by linarith [ht.2]
      exact (((differentiableAt_const (2 : ℝ)).mul differentiableAt_id).sub
        (Real.hasDerivAt_arcsin h1 h2).differentiableAt).differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' := ht
      rcases ht with ⟨htl, htr⟩
      have ht2 : t ^ 2 ≤ (1 : ℝ) / 4 := by nlinarith [htl, htr]
      have hs_pos : (0 : ℝ) < Real.sqrt (1 - t ^ 2) := by
        apply Real.sqrt_pos.mpr
        linarith
      have hs_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - t ^ 2) := by
        rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : (0 : ℝ) ≤ 1 - t ^ 2)]
        linarith
      have hd : deriv (fun t : ℝ => 2 * t - Real.arcsin t) t =
          2 - 1 / Real.sqrt (1 - t ^ 2) := by
        have h1 : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) t := (hasDerivAt_id t).const_mul 2
        have h2 := Real.hasDerivAt_arcsin (by linarith : t ≠ -1) (by linarith : t ≠ 1)
        have h3 := h1.sub h2
        have h4 : HasDerivAt (fun y : ℝ => 2 * y - Real.arcsin y)
            (2 * 1 - 1 / Real.sqrt (1 - t ^ 2)) t := h3
        rw [h4.deriv]
        ring
      rw [hd, sub_nonneg]
      rw [div_le_iff₀ hs_pos]
      linarith
  have h := hmono (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
    (Set.mem_Icc.mpr ⟨hx0.le, hx12⟩) hx0.le
  simpa using h

private lemma g_nonneg {x : ℝ} (hx0 : 0 < x) : 0 ≤ g x := by
  unfold g
  exact div_nonneg (Real.sqrt_nonneg _) (Real.arctan_pos.mpr hx0).le

private lemma g_continuousOn {s : Set ℝ} (hs : ∀ x ∈ s, 0 < x) :
    ContinuousOn g s := by
  unfold g
  apply ContinuousOn.div
  · exact Real.continuous_arcsin.continuousOn.sqrt
  · exact Real.continuous_arctan.continuousOn
  · intro x hx
    exact ne_of_gt (Real.arctan_pos.mpr (hs x hx))

private lemma g_bound {x : ℝ} (hx0 : 0 < x) (hx12 : x ≤ 1 / 2) :
    ‖g x‖ ≤ 3 * (x ^ (-(1 / 2 : ℝ) : ℝ)) := by
  have hx1 : x ≤ 1 := by linarith
  have harctan_pos : (0 : ℝ) < Real.arctan x := Real.arctan_pos.mpr hx0
  have harctan_ge : x / 2 ≤ Real.arctan x := arctan_lower hx0.le hx1
  have harcsin_le : Real.arcsin x ≤ 2 * x := arcsin_upper hx0 hx12
  have hsqrt_le : Real.sqrt (Real.arcsin x) ≤ Real.sqrt (2 * x) :=
    Real.sqrt_le_sqrt harcsin_le
  have hrpow : x ^ (-(1 / 2 : ℝ) : ℝ) = 1 / Real.sqrt x := by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hrpow, Real.norm_eq_abs, abs_of_nonneg (g_nonneg hx0)]
  have hsx_pos : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  have hsqrt2x_eq : Real.sqrt (2 * x) = Real.sqrt 2 * Real.sqrt x :=
    Real.sqrt_mul (by norm_num) x
  have hstep1 : g x ≤ Real.sqrt (2 * x) / (x / 2) := by
    unfold g
    rw [div_le_div_iff₀ harctan_pos (by positivity : (0 : ℝ) < x / 2)]
    exact mul_le_mul hsqrt_le harctan_ge (by positivity) (Real.sqrt_nonneg _)
  have heq : Real.sqrt (2 * x) / (x / 2) = (2 * Real.sqrt 2) / Real.sqrt x := by
    rw [hsqrt2x_eq]
    field_simp
    nlinarith [hsx_sq]
  have hstep2 : (2 * Real.sqrt 2) / Real.sqrt x ≤ 3 / Real.sqrt x := by
    apply div_le_div_of_nonneg_right _ hsx_pos.le
    linarith
  have hfin := hstep1.trans (heq.le.trans hstep2)
  simpa [div_eq_mul_inv] using hfin

private lemma g_integrableOn_Ioc : IntegrableOn g (Set.Ioc (0 : ℝ) 1) volume := by
  have hleft : IntegrableOn g (Set.Ioo (0 : ℝ) (1 / 2)) volume := by
    have hmajor :
        IntegrableOn (fun x : ℝ => 3 * x ^ (-(1 / 2 : ℝ) : ℝ)) (Set.Ioo 0 (1 / 2)) volume := by
      have hpow : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ) : ℝ)) (Set.Ioo 0 (1 / 2)) volume :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr
          (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
      exact hpow.const_mul 3
    have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))) :=
      (g_continuousOn (s := Set.Ioo 0 (1 / 2)) (fun x hx => hx.1)).aestronglyMeasurable
        measurableSet_Ioo
    apply Integrable.mono' hmajor hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact g_bound hx.1 hx.2.le
  have hleft' : IntegrableOn g (Set.Ioc (0 : ℝ) (1 / 2)) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hleft
  have hright : IntegrableOn g (Set.Ioc ((1 : ℝ) / 2) 1) volume := by
    have hi : IntervalIntegrable g volume ((1 : ℝ) / 2) 1 := by
      apply ContinuousOn.intervalIntegrable (μ := volume)
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
      exact g_continuousOn (s := Set.Icc ((1 : ℝ) / 2) 1) (fun x hx => by linarith [hx.1])
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)).mp hi
  have hunion := hleft'.union hright
  rw [Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 ≤ 1)] at hunion
  exact hunion

theorem p4 : p4_stmt := by
  refine ⟨∫ x in Set.Ioc (0 : ℝ) 1, g x, ?_⟩
  have ha : Tendsto id (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun _ : ℝ => (1 : ℝ)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 : ℝ)) :=
    tendsto_const_nhds
  have hcover : AECover (volume.restrict (Set.Ioc (0 : ℝ) 1)) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε : ℝ => Set.Ioc ε 1) :=
    aecover_Ioc_of_Ioc (μ := volume) ha hb
  have hlim := hcover.integral_tendsto_of_countably_generated g_integrableOn_Ioc
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))]
    with ε hε0 hε1
  have hsub : Set.Ioc ε (1 : ℝ) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨lt_of_le_of_lt hε0.le hx.1, hx.2⟩
  change (∫ x in Set.Ioc ε 1, g x ∂volume.restrict (Set.Ioc 0 1)) = ∫ x in ε..1, g x
  rw [Measure.restrict_restrict_of_subset hsub]
  exact (intervalIntegral.integral_of_le hε1.le).symm

end

end awesome_exams.ma203a.final.y2022_fall_b.p4
