module

public import awesome_exams.ma127.final.y2023_fall.p7.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open MeasureTheory

namespace awesome_exams.ma127.final.y2023_fall.p7

public section

private def D7 : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ q.1 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ q.2}

private noncomputable def F7 (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ min (Real.sin p.2) (Real.cos p.2) then p.1 else 0

private noncomputable def G7 (p : ℝ × ℝ) : ℝ :=
  polarCoord.target.indicator F7 p

private lemma preimage_region7 :
    MeasurableEquiv.finTwoArrow ⁻¹' D7 = region7 := by
  ext p
  simp only [Set.mem_preimage, D7, region7, Set.mem_ofPred_eq]
  rw [MeasurableEquiv.finTwoArrow_apply]

private lemma D7_measurable : MeasurableSet D7 := by
  have hsum : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
  exact (measurableSet_le hsum.measurable continuous_fst.measurable).inter
    (measurableSet_le hsum.measurable continuous_snd.measurable)

private lemma area7_eq_D7 : area7 = ∫ _ in D7, (1 : ℝ) := by
  unfold area7
  have hmeas : MeasurableSet region7 := by
    rw [← preimage_region7]
    exact D7_measurable.preimage MeasurableEquiv.finTwoArrow.measurable
  have h := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      MeasurableEquiv.finTwoArrow.measurableEmbedding (fun _ : ℝ × ℝ => (1 : ℝ)) D7
  rw [preimage_region7] at h
  exact h

private lemma polar_integrand_eq :
    Set.EqOn
      (fun p : ℝ × ℝ => p.1 • D7.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) (polarCoord.symm p))
      F7 polarCoord.target := by
  intro p hp
  dsimp only
  have hp' := hp
  rw [polarCoord_target] at hp'
  have hrpos : 0 < p.1 := hp'.1
  have hx : (polarCoord.symm p).1 = p.1 * Real.cos p.2 := by
    rw [polarCoord_symm_apply]
  have hy : (polarCoord.symm p).2 = p.1 * Real.sin p.2 := by
    rw [polarCoord_symm_apply]
  have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
    rw [hx, hy]
    nlinarith [Real.cos_sq_add_sin_sq p.2]
  have hmem : polarCoord.symm p ∈ D7 ↔
      p.1 ≤ min (Real.sin p.2) (Real.cos p.2) := by
    dsimp [D7]
    rw [hnorm, hx, hy]
    constructor
    · rintro ⟨hcos, hsin⟩
      apply le_min
      · have h' : p.1 * p.1 ≤ p.1 * Real.sin p.2 := by nlinarith
        exact (mul_le_mul_iff_right₀ hrpos).mp h'
      · have h' : p.1 * p.1 ≤ p.1 * Real.cos p.2 := by nlinarith
        exact (mul_le_mul_iff_right₀ hrpos).mp h'
    · intro hmin
      have hcos : p.1 ≤ Real.cos p.2 := le_trans hmin (min_le_right _ _)
      have hsin : p.1 ≤ Real.sin p.2 := le_trans hmin (min_le_left _ _)
      constructor
      · have h' := (mul_le_mul_iff_right₀ hrpos).mpr hcos
        nlinarith
      · have h' := (mul_le_mul_iff_right₀ hrpos).mpr hsin
        nlinarith
  by_cases hc : p.1 ≤ min (Real.sin p.2) (Real.cos p.2)
  · rw [Set.indicator_of_mem (hmem.mpr hc), F7, ite_eq_left hc]
    simp
  · rw [Set.indicator_of_notMem (fun h => hc (hmem.mp h)), F7, ite_eq_right hc]
    simp

private lemma F7_measurable : Measurable F7 := by
  have hset : MeasurableSet {p : ℝ × ℝ |
      p.1 ≤ min (Real.sin p.2) (Real.cos p.2)} :=
    measurableSet_le continuous_fst.measurable
      (by fun_prop : Continuous fun p : ℝ × ℝ => min (Real.sin p.2) (Real.cos p.2)).measurable
  exact Measurable.ite hset measurable_fst measurable_const

private noncomputable def S7 : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) Real.pi

private lemma S7_compact : IsCompact S7 :=
  isCompact_Icc.prod isCompact_Icc

private lemma S7_measurable : MeasurableSet S7 :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma G7_measurable : Measurable G7 :=
  F7_measurable.indicator polarCoord.open_target.measurableSet

private lemma G7_zero_outside : ∀ p, p ∉ S7 → G7 p = 0 := by
  intro p hpS
  unfold G7
  by_cases ht : p ∈ polarCoord.target
  · rw [Set.indicator_of_mem ht]
    have hp' := ht
    rw [polarCoord_target] at hp'
    have hrgt : 1 < p.1 := by
      have hnot1 : ¬ p.1 ≤ 1 := by
        intro hle
        apply hpS
        exact ⟨⟨hp'.1.le, hle⟩,
          ⟨by linarith [hp'.2.1, Real.pi_pos], by linarith [hp'.2.2, Real.pi_pos]⟩⟩
      linarith
    unfold F7
    have hnotcond : ¬ p.1 ≤ min (Real.sin p.2) (Real.cos p.2) := by
      have hminle : min (Real.sin p.2) (Real.cos p.2) ≤ 1 :=
        le_trans (min_le_right _ _) (Real.cos_le_one p.2)
      linarith
    rw [ite_eq_right hnotcond]
  · rw [Set.indicator_of_notMem ht]

private lemma G7_integrable : Integrable G7 volume := by
  have hbound : ∀ᵐ (p : ℝ × ℝ) ∂(volume.restrict S7), ‖G7 p‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem S7_measurable] with p hpS
    rw [Real.norm_eq_abs]
    unfold G7 F7
    by_cases ht : p ∈ polarCoord.target
    · rw [Set.indicator_of_mem ht]
      by_cases hc : p.1 ≤ min (Real.sin p.2) (Real.cos p.2)
      · rw [ite_eq_left hc, abs_of_nonneg hpS.1.1]
        exact hpS.1.2
      · rw [ite_eq_right hc, abs_zero]
        norm_num
    · rw [Set.indicator_of_notMem ht, abs_zero]
      norm_num
  have hIntS7 : IntegrableOn G7 S7 volume :=
    IntegrableOn.of_bound S7_compact.measure_lt_top
      (G7_measurable.aestronglyMeasurable.mono_measure Measure.restrict_le_self) 1 hbound
  exact hIntS7.integrable_of_forall_notMem_eq_zero G7_zero_outside

private lemma integral_Ioi_if_le (R : ℝ) :
    (∫ r : ℝ in Set.Ioi (0 : ℝ), (if r ≤ R then r else 0)) =
      if 0 ≤ R then R ^ 2 / 2 else 0 := by
  by_cases hR : 0 ≤ R
  · rw [ite_eq_left hR]
    have hind : (fun r : ℝ => if r ≤ R then r else 0) = (Set.Iic R).indicator id := by
      funext r
      by_cases hr : r ≤ R <;> simp [Set.indicator, hr]
    rw [hind, setIntegral_indicator measurableSet_Iic]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Iic R = Set.Ioc (0 : ℝ) R := by
      ext r
      simp [Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
    rw [hinter, ← intervalIntegral.integral_of_le hR]
    change (∫ r in (0 : ℝ)..R, r) = R ^ 2 / 2
    rw [integral_id]
    ring
  · rw [ite_eq_right hR]
    have hzero : Set.EqOn (fun r : ℝ => if r ≤ R then r else 0) (fun _ : ℝ => 0)
        (Set.Ioi (0 : ℝ)) := by
      intro r hr
      have hrpos : 0 < r := hr
      have hnot : ¬ r ≤ R := by linarith [not_le.mp hR, hrpos]
      simp [hnot]
    rw [setIntegral_congr_fun measurableSet_Ioi hzero]
    simp

private lemma inner7_eq (θ : ℝ) :
    (∫ r : ℝ, G7 (r, θ)) =
      if θ ∈ Set.Ioo (-Real.pi) Real.pi then
        (if 0 ≤ min (Real.sin θ) (Real.cos θ) then
          (min (Real.sin θ) (Real.cos θ)) ^ 2 / 2 else 0)
      else 0 := by
  unfold G7
  rw [polarCoord_target]
  by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
  · rw [ite_eq_left hθ]
    have hfun : (fun r : ℝ => (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        F7 (r, θ)) =
        (Set.Ioi (0 : ℝ)).indicator
          (fun r : ℝ => if r ≤ min (Real.sin θ) (Real.cos θ) then r else 0) := by
      funext r
      by_cases hr : r ∈ Set.Ioi (0 : ℝ)
      · have hmem : (r, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hr, hθ⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hr]
        simp [F7]
      · have hnot : (r, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := by
          intro h
          exact hr h.1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr]
    rw [hfun, integral_indicator measurableSet_Ioi]
    exact integral_Ioi_if_le _
  · rw [ite_eq_right hθ]
    have hzero : (fun r : ℝ => (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        F7 (r, θ)) = fun _ : ℝ => 0 := by
      funext r
      have hnot : (r, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := by
        intro h
        exact hθ h.2
      rw [Set.indicator_of_notMem hnot]
    rw [hzero]
    simp

private lemma trig_min_indicator (θ : ℝ) :
    (if θ ∈ Set.Ioo (-Real.pi) Real.pi then
        (if 0 ≤ min (Real.sin θ) (Real.cos θ) then
          (min (Real.sin θ) (Real.cos θ)) ^ 2 / 2 else 0)
      else 0) =
      (Set.Icc (0 : ℝ) (Real.pi / 2)).indicator
        (fun θ : ℝ => (min (Real.sin θ) (Real.cos θ)) ^ 2 / 2) θ := by
  by_cases hIcc : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)
  · have hIoo : θ ∈ Set.Ioo (-Real.pi) Real.pi := by
      constructor <;> linarith [hIcc.1, hIcc.2, Real.pi_pos]
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_mem_Icc ⟨hIcc.1, by linarith [hIcc.2, Real.pi_pos]⟩
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hIcc.1, Real.pi_pos], hIcc.2⟩
    have hmin : 0 ≤ min (Real.sin θ) (Real.cos θ) := le_min hsin hcos
    rw [ite_eq_left hIoo, ite_eq_left hmin, Set.indicator_of_mem hIcc]
  · rw [Set.indicator_of_notMem hIcc]
    by_cases hIoo : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · rw [ite_eq_left hIoo]
      have hneg : min (Real.sin θ) (Real.cos θ) < 0 := by
        have hnot : ¬ (0 ≤ θ ∧ θ ≤ Real.pi / 2) := by
          simpa [Set.mem_Icc] using hIcc
        rcases lt_or_ge θ 0 with hlt | hge
        · have hs := Real.sin_neg_of_neg_of_neg_pi_lt hlt hIoo.1
          exact lt_of_le_of_lt (min_le_left _ _) hs
        · have hgt : Real.pi / 2 < θ := by
            by_contra hle
            exact hnot ⟨hge, le_of_not_gt hle⟩
          have hc := Real.cos_neg_of_pi_div_two_lt_of_lt hgt
            (by linarith [hIoo.2, Real.pi_pos])
          exact lt_of_le_of_lt (min_le_right _ _) hc
      have hnotmin : ¬ 0 ≤ min (Real.sin θ) (Real.cos θ) := not_le.mpr hneg
      rw [ite_eq_right hnotmin]
    · rw [ite_eq_right hIoo]

private lemma trig_integral_value :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), (min (Real.sin θ) (Real.cos θ)) ^ 2 / 2) =
      Real.pi / 8 - 1 / 4 := by
  have h0 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have h4 : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hint0 : IntervalIntegrable
      (fun θ : ℝ => (min (Real.sin θ) (Real.cos θ)) ^ 2 / 2) volume 0 (Real.pi / 4) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hint1 : IntervalIntegrable
      (fun θ : ℝ => (min (Real.sin θ) (Real.cos θ)) ^ 2 / 2)
      volume (Real.pi / 4) (Real.pi / 2) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hint1]
  have hleft : (∫ θ in (0 : ℝ)..(Real.pi / 4),
      (min (Real.sin θ) (Real.cos θ)) ^ 2 / 2) =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 4), Real.sin θ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only
    rw [Set.uIcc_of_le h0] at hθ
    have hsinle : Real.sin θ ≤ Real.cos θ := by
      have hs : Real.sin θ ≤ Real.sin (Real.pi / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos])
          (by linarith [Real.pi_pos]) hθ.2
      have hc : Real.cos (Real.pi / 4) ≤ Real.cos θ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos]) hθ.2
      rw [Real.sin_pi_div_four] at hs
      rw [Real.cos_pi_div_four] at hc
      linarith
    rw [min_eq_left hsinle]
    ring
  have hright : (∫ θ in (Real.pi / 4)..(Real.pi / 2),
      (min (Real.sin θ) (Real.cos θ)) ^ 2 / 2) =
      (1 / 2 : ℝ) * ∫ θ in (Real.pi / 4)..(Real.pi / 2), Real.cos θ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only
    rw [Set.uIcc_of_le h4] at hθ
    have hcosle : Real.cos θ ≤ Real.sin θ := by
      have hs : Real.sin (Real.pi / 4) ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          hθ.2 hθ.1
      have hc : Real.cos θ ≤ Real.cos (Real.pi / 4) :=
        Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [hθ.2, Real.pi_pos]) hθ.1
      rw [Real.sin_pi_div_four] at hs
      rw [Real.cos_pi_div_four] at hc
      linarith
    rw [min_eq_right hcosle]
    ring
  rw [hleft, hright]
  rw [integral_sin_sq, integral_cos_sq]
  rw [Real.sin_zero, Real.cos_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsqrt : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ring_nf
  nlinarith [hsqrt]

theorem p7 : p7_stmt := by
  unfold p7_stmt
  rw [area7_eq_D7]
  have hstep1 : (∫ q in D7, (1 : ℝ)) =
      ∫ q : ℝ × ℝ, D7.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) q :=
    (integral_indicator D7_measurable).symm
  rw [hstep1]
  have hstep2 : (∫ q : ℝ × ℝ, D7.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) q) =
      ∫ p in polarCoord.target,
        p.1 • D7.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) (polarCoord.symm p) :=
    (integral_comp_polarCoord_symm (D7.indicator (fun _ : ℝ × ℝ => (1 : ℝ)))).symm
  rw [hstep2]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet polar_integrand_eq]
  rw [← integral_indicator polarCoord.open_target.measurableSet]
  change (∫ p : ℝ × ℝ, G7 p) = Real.pi / 8 - 1 / 4
  have hGintProd : Integrable G7 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have h := G7_integrable
    rwa [Measure.volume_eq_prod ℝ ℝ] at h
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [MeasureTheory.integral_prod_symm (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) (f := G7) hGintProd]
  have hinner : (fun θ : ℝ => ∫ r : ℝ, G7 (r, θ)) =
      fun θ : ℝ => if θ ∈ Set.Ioo (-Real.pi) Real.pi then
        (if 0 ≤ min (Real.sin θ) (Real.cos θ) then
          (min (Real.sin θ) (Real.cos θ)) ^ 2 / 2 else 0)
      else 0 := by
    funext θ
    exact inner7_eq θ
  rw [hinner]
  have htrig : (fun θ : ℝ => if θ ∈ Set.Ioo (-Real.pi) Real.pi then
        (if 0 ≤ min (Real.sin θ) (Real.cos θ) then
          (min (Real.sin θ) (Real.cos θ)) ^ 2 / 2 else 0)
      else 0) =
      (Set.Icc (0 : ℝ) (Real.pi / 2)).indicator
        (fun θ : ℝ => (min (Real.sin θ) (Real.cos θ)) ^ 2 / 2) := by
    funext θ
    exact trig_min_indicator θ
  rw [htrig, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  exact trig_integral_value

end

end awesome_exams.ma127.final.y2023_fall.p7
