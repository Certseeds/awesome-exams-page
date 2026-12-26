module

public import awesome_exams.ma212.final.y2021_fall.p1_1.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Linter.HaveILetI
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.final.y2021_fall.p1_1

open MeasureTheory ProbabilityTheory

public section

private lemma p1_1_main :
    ∀ (f : ℝ → ℝ), Measurable f → (∀ x : ℝ, 0 ≤ f x) →
      (∀ x : ℝ, f (-x) = f x) → Integrable f volume →
      (∫ x : ℝ, f x = 1) →
      ∀ a : ℝ, 0 < a →
        ProbabilityTheory.cdf (densityMeasure f) (-a) =
          (1 : ℝ) / 2 - ∫ x in (0 : ℝ)..a, f x := by
  intro f hf hnonneg heven hint htotal a ha
  have hnn : 0 ≤ᵐ[volume] f := ae_of_all _ hnonneg
  have hlin : ENNReal.ofReal (∫ x : ℝ, f x) = ∫⁻ x : ℝ, ENNReal.ofReal (f x) :=
    ofReal_integral_eq_lintegral_ofReal hint hnn
  haveI hprob : IsProbabilityMeasure (densityMeasure f) := by
    constructor
    unfold densityMeasure
    rw [withDensity_apply _ MeasurableSet.univ]
    have htot : ∫⁻ x : ℝ, ENNReal.ofReal (f x) = 1 := by
      rw [← hlin, htotal, ENNReal.ofReal_one]
    simpa using htot
  rw [cdf_eq_real]
  have hden : (densityMeasure f).real (Set.Iic (-a)) =
      ∫ x in Set.Iic (-a), f x := by
    unfold densityMeasure
    rw [withDensity_real_apply_eq_integral
      (f := fun x : ℝ => ENNReal.ofReal (f x)) (s := Set.Iic (-a))
      (hf.ennreal_ofReal).aemeasurable
      (ae_of_all _ (fun x _ => ENNReal.ofReal_lt_top))
      measurableSet_Iic.nullMeasurableSet]
    refine setIntegral_congr_fun measurableSet_Iic (fun x _ => ?_)
    rw [ENNReal.toReal_ofReal (hnonneg x)]
  rw [hden]
  have hsymm : ∫ x in Set.Iic (-a), f x = ∫ x in Set.Ioi a, f x := by
    have h := integral_comp_neg_Iic (-a) f
    simp only [neg_neg] at h
    have hleft : ∫ x in Set.Iic (-a), f (-x) = ∫ x in Set.Iic (-a), f x := by
      refine setIntegral_congr_fun measurableSet_Iic (fun x _ => ?_)
      exact heven x
    rw [hleft] at h
    exact h
  have htot0 : (1 : ℝ) = (∫ x in Set.Iic (0 : ℝ), f x) +
      (∫ x in Set.Ioi (0 : ℝ), f x) := by
    rw [← htotal, ← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact setIntegral_union (s := Set.Iic (0 : ℝ)) (t := Set.Ioi (0 : ℝ))
      (by
        rw [Set.disjoint_left]
        intro x h1 h2
        exact not_lt_of_ge h1 h2)
      measurableSet_Ioi hint.integrableOn hint.integrableOn
  have hs0 : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
    have h := integral_comp_neg_Iic 0 f
    simp only [neg_zero] at h
    have hleft : ∫ x in Set.Iic (0 : ℝ), f (-x) = ∫ x in Set.Iic (0 : ℝ), f x := by
      refine setIntegral_congr_fun measurableSet_Iic (fun x _ => ?_)
      exact heven x
    rw [hleft] at h
    exact h
  have hic0 : ∫ x in Set.Iic (0 : ℝ), f x = (1 : ℝ) / 2 := by linarith
  have hIic_a : ∫ x in Set.Iic a, f x =
      (1 : ℝ) / 2 + (∫ x in (0 : ℝ)..a, f x) := by
    have hunion : Set.Iic a = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) a := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        by_cases h0 : x ≤ 0
        · exact Or.inl h0
        · exact Or.inr ⟨lt_of_not_ge h0, hx⟩
      · rintro (h | h)
        · linarith
        · linarith [h.2]
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc (0 : ℝ) a) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      exact not_lt_of_ge h1 h2.1
    have hsplit : ∫ x in Set.Iic a, f x =
        (∫ x in Set.Iic (0 : ℝ), f x) + (∫ x in Set.Ioc (0 : ℝ) a, f x) := by
      rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn
    rw [hsplit]
    have hIoc : ∫ x in Set.Ioc (0 : ℝ) a, f x = ∫ x in (0 : ℝ)..a, f x :=
      (intervalIntegral.integral_of_le ha.le).symm
    rw [hIoc, hic0]
  have htot_a : (1 : ℝ) = (∫ x in Set.Iic a, f x) + (∫ x in Set.Ioi a, f x) := by
    rw [← htotal, ← setIntegral_univ, ← Set.Iic_union_Ioi (a := a)]
    exact setIntegral_union (s := Set.Iic a) (t := Set.Ioi a)
      (by
        rw [Set.disjoint_left]
        intro x h1 h2
        exact not_lt_of_ge h1 h2)
      measurableSet_Ioi hint.integrableOn hint.integrableOn
  rw [hsymm]
  linarith

theorem p1_1 : p1_1_stmt := by
  refine ⟨p1_1_main, ?_⟩
  let f : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 / 2 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Icc
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x => by
    unfold f; by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]
  have hf_even : ∀ x : ℝ, f (-x) = f x := fun x => by
    unfold f
    have hiff : -x ∈ Set.Icc (-1 : ℝ) 1 ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
      simp only [Set.mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
  have hf_int : Integrable f volume := by
    have hconst : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ)) (Set.Icc (-1 : ℝ) 1) volume :=
      integrableOn_const (by rw [Real.volume_Icc]; simp)
    exact (integrable_indicator_iff measurableSet_Icc).mpr hconst
  have hf_tot : ∫ x : ℝ, f x = 1 := by
    unfold f
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  haveI : IsProbabilityMeasure (densityMeasure f) := by
    constructor
    unfold densityMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_tot, ENNReal.ofReal_one]
  have hI : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), f x = 1 / 4 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hcongr : ∫ x in Set.Ioc (0 : ℝ) (1 / 2), f x =
        ∫ _ in Set.Ioc (0 : ℝ) (1 / 2), (1 / 2 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      unfold f
      exact Set.indicator_of_mem (s := Set.Icc (-1 : ℝ) 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩ _
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hFm : ProbabilityTheory.cdf (densityMeasure f) (-(1 / 2 : ℝ)) = 1 / 4 := by
    rw [p1_1_main f hf_meas hf_nn hf_even hf_int hf_tot (1 / 2) (by norm_num), hI]
    norm_num
  have hFp : ProbabilityTheory.cdf (densityMeasure f) (1 / 2 : ℝ) = 3 / 4 := by
    rw [cdf_eq_real]
    unfold densityMeasure
    rw [withDensity_real_apply_eq_integral
      (f := fun x : ℝ => ENNReal.ofReal (f x)) (s := Set.Iic (1 / 2 : ℝ))
      hf_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ _ => ENNReal.ofReal_lt_top)
      measurableSet_Iic.nullMeasurableSet]
    have hcongr : ∫ x in Set.Iic (1 / 2 : ℝ), (ENNReal.ofReal (f x)).toReal =
        ∫ x in Set.Iic (1 / 2 : ℝ), f x := by
      refine setIntegral_congr_fun measurableSet_Iic fun x _ => ENNReal.toReal_ofReal (hf_nn x)
    rw [hcongr]
    unfold f
    have hinter : Set.Iic (1 / 2 : ℝ) ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) (1 / 2) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      hinter, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨f, 1 / 2, hf_meas, hf_nn, hf_even, hf_int, hf_tot, by norm_num, ?_, ?_, ?_⟩
  · rw [hFm, hI]; norm_num
  · rw [hFm, hFp]; norm_num
  · rw [hFm, hFp]; norm_num

end

end awesome_exams.ma212.final.y2021_fall.p1_1
