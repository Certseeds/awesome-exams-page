module

public import awesome_exams.ma212.midterm.y2021_spring.p3_4.statement
import Aesop.Main
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.CDF
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.NormNum.RealSqrt

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_4

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

private lemma pdfX34_nonneg (c : ℝ) (hc : 0 ≤ c) (x : ℝ) : 0 ≤ pdfX34 c x := by
  unfold pdfX34
  split_ifs with h
  · exact mul_nonneg hc h.1.le
  · rfl

private lemma pdfX34_measurable (c : ℝ) :
    Measurable (fun x : ℝ => pdfX34 c x) := by
  have hset : MeasurableSet {x : ℝ | 0 < x ∧ x < 2} := by measurability
  unfold pdfX34
  exact Measurable.ite hset (measurable_const.mul measurable_id) measurable_const

private lemma pdfX34_eq_indicator (c : ℝ) :
    (fun x : ℝ => pdfX34 c x) =
      (Set.Ioo (0 : ℝ) 2).indicator (fun x => c * x) := by
  funext x
  unfold pdfX34
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 2
  · have hcond : 0 < x ∧ x < 2 := hx
    rw [ite_eq_left hcond, Set.indicator_of_mem hx]
  · have hnot : ¬ (0 < x ∧ x < 2) := hx
    rw [ite_eq_right hnot, Set.indicator_of_notMem hx]

private lemma measureX34_real_apply {c : ℝ} (hc : 0 ≤ c) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (measureX34 c).real S = ∫ x in S, pdfX34 c x := by
  unfold measureX34
  rw [withDensity_real_apply _ hS]
  have hfm : AEStronglyMeasurable (fun x : ℝ => pdfX34 c x) (volume.restrict S) :=
    (pdfX34_measurable c).aestronglyMeasurable.restrict
  have hnn : 0 ≤ᵐ[volume.restrict S] (fun x : ℝ => pdfX34 c x) :=
    ae_of_all _ (fun x => pdfX34_nonneg c hc x)
  exact (integral_eq_lintegral_of_nonneg_ae hnn hfm).symm

private lemma integral_cx (c t : ℝ) :
    (∫ x in (0 : ℝ)..t, c * x) = c * (t ^ 2 / 2) := by
  have hcongr : (∫ x in (0 : ℝ)..t, c * x) =
      ∫ x in (0 : ℝ)..t, c * x ^ 1 := by
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_pow (a := (0 : ℝ)) (b := t) 1]
  ring

private lemma integral_half_x (t : ℝ) :
    (∫ x in (0 : ℝ)..t, (1 / 2) * x) = t ^ 2 / 4 := by
  rw [integral_cx]
  ring

private lemma measureX34_univ_real (c : ℝ) (hc : 0 ≤ c) :
    (measureX34 c).real Set.univ = 2 * c := by
  rw [measureX34_real_apply hc MeasurableSet.univ, setIntegral_univ,
    pdfX34_eq_indicator c, integral_indicator measurableSet_Ioo]
  have hconv : (∫ x in Set.Ioo (0 : ℝ) 2, c * x) =
      ∫ x in (0 : ℝ)..2, c * x := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hconv, integral_cx]
  norm_num
  ring

private lemma measureX34_half_prob : IsProbabilityMeasure (measureX34 (1 / 2)) := by
  rw [isProbabilityMeasure_iff_real]
  rw [measureX34_univ_real (1 / 2) (by norm_num)]
  norm_num

private lemma measureX34_prob_iff (c : ℝ) :
    IsProbabilityMeasure (measureX34 c) ↔ c = 1 / 2 := by
  constructor
  · intro hP
    by_cases hc : c ≤ 0
    · exfalso
      have hzero : (fun x : ℝ => ENNReal.ofReal (pdfX34 c x)) = fun _ => 0 := by
        funext x
        unfold pdfX34
        by_cases hx : 0 < x ∧ x < 2
        · rw [ite_eq_left hx]
          exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hc hx.1.le)
        · rw [ite_eq_right hx]
          simp
      have huniv : (measureX34 c) Set.univ = 1 := hP.measure_univ
      unfold measureX34 at huniv
      rw [hzero] at huniv
      simp at huniv
    · have hcpos : 0 < c := lt_of_not_ge hc
      have hreal := measureX34_univ_real c hcpos.le
      have huniv : (measureX34 c).real Set.univ = 1 := by
        haveI := hP
        exact probReal_univ
      rw [hreal] at huniv
      linarith
  · intro hc
    rw [hc]
    exact measureX34_half_prob

private noncomputable def unifY34 : Measure ℝ :=
  ENNReal.ofReal ((1 : ℝ) / 4) • volume.restrict (Set.Ioo (0 : ℝ) 4)

private lemma unifY34_real_apply {S : Set ℝ} (hS : MeasurableSet S) :
    unifY34.real S = (1 / 4) * volume.real (S ∩ Set.Ioo (0 : ℝ) 4) := by
  unfold unifY34
  rw [measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rw [measureReal_restrict_apply hS]

private lemma unifY34_prob : IsProbabilityMeasure unifY34 := by
  rw [isProbabilityMeasure_iff_real]
  have h := unifY34_real_apply (S := Set.univ) MeasurableSet.univ
  simp only [Set.univ_inter] at h
  rw [h, Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

private lemma unifY34_eq_density :
    unifY34 = volume.withDensity (fun y : ℝ => ENNReal.ofReal (pdfY34 y)) := by
  unfold unifY34
  have hfun : (fun y : ℝ => ENNReal.ofReal (pdfY34 y)) =
      (Set.Ioo (0 : ℝ) 4).indicator (fun _ => ENNReal.ofReal (1 / 4)) := by
    funext y
    unfold pdfY34
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) 4
    · have hcond : 0 < y ∧ y < 4 := hy
      rw [ite_eq_left hcond, Set.indicator_of_mem hy]
    · have hnot : ¬ (0 < y ∧ y < 4) := hy
      rw [ite_eq_right hnot, Set.indicator_of_notMem hy]
      simp
  rw [hfun, withDensity_indicator measurableSet_Ioo, withDensity_const]

private lemma lawY34_real_Iic (y : ℝ) :
    lawY34.real (Set.Iic y) = unifY34.real (Set.Iic y) := by
  unfold lawY34
  have hmeas_sq : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  rw [map_measureReal_apply hmeas_sq measurableSet_Iic,
    unifY34_real_apply measurableSet_Iic]
  change (measureX34 (1 / 2)).real {x : ℝ | x ^ 2 ≤ y} =
      (1 / 4) * volume.real (Set.Iic y ∩ Set.Ioo (0 : ℝ) 4)
  have hSmeas : MeasurableSet {x : ℝ | x ^ 2 ≤ y} :=
    measurableSet_le (measurable_id.pow_const 2) measurable_const
  by_cases hy0 : y < 0
  · have hS : {x : ℝ | x ^ 2 ≤ y} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hy0 (sq_nonneg x)
    have hI : Set.Iic y ∩ Set.Ioo (0 : ℝ) 4 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hx, h0, _⟩
        linarith
      · intro h
        exact False.elim h
    rw [measureX34_real_apply (by norm_num : (0 : ℝ) ≤ 1 / 2) hSmeas, hS, hI]
    simp
  · by_cases hy4 : y < 4
    · have hy0le : (0 : ℝ) ≤ y := le_of_not_gt hy0
      have hS : {x : ℝ | x ^ 2 ≤ y} ∩ Set.Ioo (0 : ℝ) 2 = Set.Ioc (0 : ℝ) (Real.sqrt y) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioc]
        constructor
        · rintro ⟨hle, hx0, _⟩
          exact ⟨hx0, (Real.le_sqrt hx0.le hy0le).mpr hle⟩
        · rintro ⟨hx0, hxs⟩
          have hsq : x ^ 2 ≤ y := (Real.le_sqrt hx0.le hy0le).mp hxs
          have hsqrt_lt : Real.sqrt y < Real.sqrt 4 := Real.sqrt_lt_sqrt hy0le hy4
          have hsqrt2 : Real.sqrt 4 = 2 := by norm_num
          rw [hsqrt2] at hsqrt_lt
          exact ⟨hsq, hx0, lt_of_le_of_lt hxs hsqrt_lt⟩
      have hI : Set.Iic y ∩ Set.Ioo (0 : ℝ) 4 = Set.Ioc (0 : ℝ) y := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        constructor
        · rintro ⟨hx, h0, _⟩
          exact ⟨h0, hx⟩
        · rintro ⟨h0, hx⟩
          exact ⟨hx, h0, lt_of_le_of_lt hx hy4⟩
      rw [measureX34_real_apply (by norm_num : (0 : ℝ) ≤ 1 / 2) hSmeas,
        pdfX34_eq_indicator (1 / 2), setIntegral_indicator measurableSet_Ioo,
        hS, hI, Real.volume_real_Ioc_of_le hy0le]
      have hconv : (∫ x in Set.Ioc (0 : ℝ) (Real.sqrt y), (1 / 2) * x) =
          ∫ x in (0 : ℝ)..(Real.sqrt y), (1 / 2) * x := by
        rw [← intervalIntegral.integral_of_le (Real.sqrt_nonneg y)]
      rw [hconv, integral_half_x, Real.sq_sqrt hy0le]
      ring
    · have hy4le : (4 : ℝ) ≤ y := le_of_not_gt hy4
      have hS : {x : ℝ | x ^ 2 ≤ y} ∩ Set.Ioo (0 : ℝ) 2 = Set.Ioo (0 : ℝ) 2 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
        constructor
        · rintro ⟨_, hx0, hx2⟩
          exact ⟨hx0, hx2⟩
        · rintro ⟨hx0, hx2⟩
          refine ⟨?_, hx0, hx2⟩
          have hx2sq : x ^ 2 < 4 := by nlinarith [hx2, hx0]
          linarith
      have hI : Set.Iic y ∩ Set.Ioo (0 : ℝ) 4 = Set.Ioo (0 : ℝ) 4 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo]
        constructor
        · rintro ⟨_, h0, h4⟩
          exact ⟨h0, h4⟩
        · rintro ⟨h0, h4⟩
          exact ⟨le_trans (le_of_lt h4) hy4le, h0, h4⟩
      rw [measureX34_real_apply (by norm_num : (0 : ℝ) ≤ 1 / 2) hSmeas,
        pdfX34_eq_indicator (1 / 2), setIntegral_indicator measurableSet_Ioo,
        hS, hI, Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 4)]
      have hconv : (∫ x in Set.Ioo (0 : ℝ) 2, (1 / 2) * x) =
          ∫ x in (0 : ℝ)..2, (1 / 2) * x := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hconv, integral_half_x]
      norm_num

private lemma lawY34_eq_unifY34 : lawY34 = unifY34 := by
  haveI hXprob : IsProbabilityMeasure (measureX34 (1 / 2)) := measureX34_half_prob
  haveI hYprob : IsProbabilityMeasure lawY34 := by
    unfold lawY34
    infer_instance
  haveI hunif : IsProbabilityMeasure unifY34 := unifY34_prob
  apply Measure.eq_of_cdf
  ext y
  rw [cdf_eq_real, cdf_eq_real]
  exact lawY34_real_Iic y

theorem p3_4 : p3_4_stmt := by
  refine ⟨fun c hP => (measureX34_prob_iff c).mp hP, measureX34_half_prob, ?_, ?_, ?_⟩
  · haveI hXprob : IsProbabilityMeasure (measureX34 (1 / 2)) := measureX34_half_prob
    unfold lawY34
    infer_instance
  · exact lawY34_eq_unifY34.trans unifY34_eq_density
  · exact lawY34_eq_unifY34

end

end awesome_exams.ma212.midterm.y2021_spring.p3_4
