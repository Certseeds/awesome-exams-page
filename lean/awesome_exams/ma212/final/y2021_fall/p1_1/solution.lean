module

public import awesome_exams.ma212.final.y2021_fall.p1_1.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.final.y2021_fall.p1_1

open MeasureTheory ProbabilityTheory

public section

theorem p1_1 : p1_1_stmt := by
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

end

end awesome_exams.ma212.final.y2021_fall.p1_1
