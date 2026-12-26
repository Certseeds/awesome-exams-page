module

public import awesome_exams.ma212.midterm.y2025_spring.p2_8.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_8

open MeasureTheory

@[expose] public section

private def region28 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ p.1 ^ 2 < p.2 ∧ p.2 < p.1}

private lemma region28_measurable : MeasurableSet region28 := by
  unfold region28
  measurability

private lemma volume_region28 :
    (volume : Measure (ℝ × ℝ)) region28 = ENNReal.ofReal (1 / 6) := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.prod_apply region28_measurable]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' region28) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ => ENNReal.ofReal (x - x ^ 2)) x := by
    intro x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · have hx' : 0 < x ∧ x < 1 := hx
      rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' region28 = Set.Ioo (x ^ 2) x := by
        ext y
        simp only [Set.mem_preimage, region28, Set.mem_ofPred_eq, Set.mem_Ioo]
        constructor
        · rintro ⟨_, _, h1, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨hx'.1, hx'.2, h1, h2⟩
      rw [hpre, Real.volume_Ioo]
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' region28 = ∅ := by
        ext y
        simp only [Set.mem_preimage, region28, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]
        intro h
        exact hx ⟨h.1, h.2.1⟩
      rw [hpre, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioo]
  have hcont : ContinuousOn (fun x : ℝ => x - x ^ 2) (Set.Icc (0 : ℝ) 1) :=
    (continuous_id.sub (continuous_pow 2)).continuousOn
  have hintIcc : IntegrableOn (fun x : ℝ => x - x ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    ContinuousOn.integrableOn_compact isCompact_Icc hcont
  have hint : IntegrableOn (fun x : ℝ => x - x ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
    hintIcc.mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (fun x : ℝ => x - x ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change 0 ≤ x - x ^ 2
    have hxpos : 0 ≤ x := le_of_lt hx.1
    have hx1 : x ≤ 1 := le_of_lt hx.2
    rw [show x - x ^ 2 = x * (1 - x) by ring]
    exact mul_nonneg hxpos (sub_nonneg.mpr hx1)
  have hlin := ofReal_integral_eq_lintegral_ofReal
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) hint hnn
  rw [← hlin]
  have hintval : ∫ x in Set.Ioo (0 : ℝ) 1, (x - x ^ 2) = 1 / 6 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hI := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun x : ℝ => x) (g := fun x : ℝ => x ^ 2)
      (continuous_id.intervalIntegrable _ _)
      ((continuous_pow 2).intervalIntegrable _ _)
    have e : ∫ x in (0 : ℝ)..1, (x - x ^ 2) =
        (∫ x in (0 : ℝ)..1, x) - (∫ x in (0 : ℝ)..1, x ^ 2) := by
      exact hI
    rw [e, integral_id, integral_pow]
    norm_num
  rw [hintval]

private lemma jointMeasure28_eq_smul (k : ℝ) :
    jointMeasure28 k = ENNReal.ofReal k • volume.restrict region28 := by
  unfold jointMeasure28
  rw [show (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF28 k p.1 p.2)) =
      region28.indicator (fun _ => ENNReal.ofReal k) from ?_]
  · rw [withDensity_indicator region28_measurable, withDensity_const]
  · funext p
    by_cases hp : p ∈ region28
    · have hp' : 0 < p.1 ∧ p.1 < 1 ∧ p.1 ^ 2 < p.2 ∧ p.2 < p.1 := hp
      rw [Set.indicator_of_mem hp]
      unfold jointPDF28
      rw [ite_eq_left hp']
    · rw [Set.indicator_of_notMem hp]
      have hp' : ¬ (0 < p.1 ∧ p.1 < 1 ∧ p.1 ^ 2 < p.2 ∧ p.2 < p.1) := by
        intro h
        exact hp h
      unfold jointPDF28
      rw [ite_eq_right hp', ENNReal.ofReal_zero]

private lemma volume_region28_real :
    (volume : Measure (ℝ × ℝ)).real region28 = 1 / 6 := by
  rw [measureReal_def, volume_region28, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 6)]

theorem p2_8 : p2_8_stmt := by
  have hprob6 : IsProbabilityMeasure (jointMeasure28 6) := by
    rw [isProbabilityMeasure_iff_real]
    have hreal : (jointMeasure28 6).real Set.univ = 1 := by
      rw [jointMeasure28_eq_smul, measureReal_ennreal_smul_apply,
        measureReal_restrict_apply_univ, volume_region28_real]
      rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    rw [hreal]
  refine ⟨hprob6, ?_⟩
  intro k
  have hreal : (jointMeasure28 k).real Set.univ = max k 0 / 6 := by
    rw [jointMeasure28_eq_smul, measureReal_ennreal_smul_apply,
      measureReal_restrict_apply_univ, volume_region28_real,
      ENNReal.toReal_ofReal']
    ring
  rw [isProbabilityMeasure_iff_real, hreal]
  constructor
  · intro h
    have hmax : max k 0 = 6 := by linarith
    by_cases hk : k ≤ 0
    · rw [max_eq_right hk] at hmax
      norm_num at hmax
    · rw [max_eq_left (le_of_not_ge hk)] at hmax
      exact hmax
  · rintro rfl
    norm_num

end

end awesome_exams.ma212.midterm.y2025_spring.p2_8
