module

public import awesome_exams.ma212.midterm.y2025_spring.p2_3.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_3

open MeasureTheory

@[expose] public section

private lemma uniformHalf23_prob {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (uniformHalf23 a) := by
  rw [isProbabilityMeasure_iff_real]
  unfold uniformHalf23
  rw [measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (div_nonneg (by norm_num) ha.le)]
  rw [measureReal_restrict_apply_univ]
  have hI : (volume.real (Set.Ioo (0 : ℝ) (a / 2))) = a / 2 := by
    rw [Real.volume_real_Ioo_of_le (le_of_lt (half_pos ha))]
    ring
  rw [hI]
  field_simp [ha.ne']

private lemma integral_half_sub {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioo (0 : ℝ) (a / 2), (a / 2 - x) = a ^ 2 / 8 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (le_of_lt (half_pos ha))]
  have hI := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := a / 2)
    (f := fun _ : ℝ => a / 2) (g := fun x : ℝ => x)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
  have e : ∫ x in (0 : ℝ)..(a / 2), (a / 2 - x) =
      (∫ x in (0 : ℝ)..(a / 2), (a / 2)) - ∫ x in (0 : ℝ)..(a / 2), x := by
    simpa using hI
  rw [e, intervalIntegral.integral_const, integral_id]
  simp
  ring

private lemma lintegral_half_sub {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Set.Ioo (0 : ℝ) (a / 2), ENNReal.ofReal (a / 2 - x) =
      ENNReal.ofReal (a ^ 2 / 8) := by
  have hcont : ContinuousOn (fun x : ℝ => a / 2 - x) (Set.Icc (0 : ℝ) (a / 2)) :=
    (continuous_const.sub continuous_id).continuousOn
  have hintIcc : IntegrableOn (fun x : ℝ => a / 2 - x) (Set.Icc (0 : ℝ) (a / 2)) volume :=
    ContinuousOn.integrableOn_compact isCompact_Icc hcont
  have hint : IntegrableOn (fun x : ℝ => a / 2 - x) (Set.Ioo (0 : ℝ) (a / 2)) volume :=
    hintIcc.mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (a / 2))] (fun x : ℝ => a / 2 - x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change 0 ≤ a / 2 - x
    linarith [hx.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_half_sub ha]

private lemma pair23_triangle {a : ℝ} (ha : 0 < a) :
    pair23 a {p : ℝ × ℝ | p.1 + p.2 ≤ a / 2} = ENNReal.ofReal (1 / 2) := by
  unfold pair23 uniformHalf23
  set c : ENNReal := ENNReal.ofReal (2 / a)
  set I : Set ℝ := Set.Ioo (0 : ℝ) (a / 2)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, smul_apply, smul_eq_mul]
  have hcnonneg : 0 ≤ 2 / a := div_nonneg (by norm_num) ha.le
  have hSmeas : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ a / 2} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hprod : ((volume.restrict I).prod (volume.restrict I))
      {p : ℝ × ℝ | p.1 + p.2 ≤ a / 2} = ENNReal.ofReal (a ^ 2 / 8) := by
    rw [Measure.prod_apply hSmeas]
    change ∫⁻ x in I, (volume.restrict I) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ a / 2})
      ∂volume = ENNReal.ofReal (a ^ 2 / 8)
    have hsec : ∀ x ∈ I, (volume.restrict I)
        (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ a / 2}) =
          ENNReal.ofReal (a / 2 - x) := by
      intro x hx
      have hxpos : 0 < x := hx.1
      have hxlt : x < a / 2 := hx.2
      have hpremeas : MeasurableSet
          (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ a / 2}) := by
        exact hSmeas.preimage (by fun_prop : Measurable (fun y : ℝ => (x, y)))
      rw [Measure.restrict_apply hpremeas]
      have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ a / 2} ∩ I =
          Set.Ioc (0 : ℝ) (a / 2 - x) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
        constructor
        · rintro ⟨hxy, hy0, hy2⟩
          exact ⟨hy0, by linarith [hxy]⟩
        · rintro ⟨hy0, hyle⟩
          exact ⟨by linarith [hyle], hy0, by linarith [hyle, hxpos]⟩
      rw [hpre, Real.volume_Ioc]
      simp
    rw [setLIntegral_congr_fun measurableSet_Ioo hsec, lintegral_half_sub ha]
  rw [hprod]
  rw [← ENNReal.ofReal_mul hcnonneg]
  rw [← ENNReal.ofReal_mul (mul_nonneg hcnonneg hcnonneg)]
  have hval : (2 / a) * (2 / a) * (a ^ 2 / 8) = 1 / 2 := by
    field_simp [ha.ne']
    ring
  rw [hval]

theorem p2_3 : p2_3_stmt := by
  intro a ha
  haveI hprobU : IsProbabilityMeasure (uniformHalf23 a) := uniformHalf23_prob ha
  have hpairprob : IsProbabilityMeasure (pair23 a) := by
    unfold pair23
    infer_instance
  refine ⟨hprobU, hpairprob, ?_⟩
  rw [measureReal_def, pair23_triangle ha, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end

end awesome_exams.ma212.midterm.y2025_spring.p2_3
