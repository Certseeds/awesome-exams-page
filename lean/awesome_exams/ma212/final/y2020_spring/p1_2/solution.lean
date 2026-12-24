module

public import awesome_exams.ma212.final.y2020_spring.p1_2.statement
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.unnecessarySimpa false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2020_spring.p1_2

public section

open MeasureTheory
open scoped ENNReal

private lemma measurable_density12 (c : ℝ) :
    Measurable (fun x : ℝ => ENNReal.ofReal (density12 c x)) := by
  have hleft : Measurable (fun x : ℝ => c * Real.exp (-2 * x)) := by fun_prop
  have hreal : Measurable (fun x : ℝ => density12 c x) := by
    unfold density12
    exact Measurable.ite measurableSet_Ici hleft measurable_const
  exact ENNReal.measurable_ofReal.comp hreal

private lemma density12_eq_indicator (c : ℝ) :
    density12 c = (Set.Ici (0 : ℝ)).indicator (fun x : ℝ => c * Real.exp (-2 * x)) := by
  funext x
  unfold density12
  by_cases hx : (0 : ℝ) ≤ x
  · simp [hx, Set.indicator_of_mem]
  · simp [hx, Set.indicator_of_notMem]

private lemma integrable_density12 (c : ℝ) :
    Integrable (fun x : ℝ => density12 c x) volume := by
  rw [density12_eq_indicator]
  rw [integrable_indicator_iff measurableSet_Ici]
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-2 * x)) (Set.Ioi (0 : ℝ)) volume := by
    simpa using exp_neg_integrableOn_Ioi (0 : ℝ) (b := 2) (by norm_num)
  have hci : IntegrableOn (fun x : ℝ => Real.exp (-2 * x)) (Set.Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hbase
  have hconst : IntegrableOn (fun x : ℝ => c * Real.exp (-2 * x)) (Set.Ici (0 : ℝ)) volume :=
    hci.const_mul c
  exact hconst

private lemma density12_nonneg {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 ≤ density12 c x := by
  unfold density12
  split_ifs with hx
  · positivity
  · exact le_rfl

private lemma integral_density12 (c : ℝ) :
    ∫ x : ℝ, density12 c x ∂volume = c / 2 := by
  rw [density12_eq_indicator]
  rw [integral_indicator measurableSet_Ici]
  rw [show (∫ x : ℝ in Set.Ici (0 : ℝ), c * Real.exp (-2 * x) ∂volume) =
      c * ∫ x : ℝ in Set.Ici (0 : ℝ), Real.exp (-2 * x) ∂volume by
    rw [integral_const_mul]]
  rw [integral_Ici_eq_integral_Ioi]
  have hexp : (∫ x : ℝ in Set.Ioi (0 : ℝ), Real.exp (-2 * x) ∂volume) = 1 / 2 := by
    have h := integral_exp_mul_Ioi (a := -2) (by norm_num) (0 : ℝ)
    simpa using h
  rw [hexp]
  ring

private lemma integral_x_density12 (c : ℝ) :
    ∫ x : ℝ, x * density12 c x ∂volume = c / 4 := by
  rw [density12_eq_indicator]
  have hstep : (fun x : ℝ => x * (Set.Ici (0 : ℝ)).indicator
      (fun y : ℝ => c * Real.exp (-2 * y)) x) =
      (Set.Ici (0 : ℝ)).indicator (fun x : ℝ => x * (c * Real.exp (-2 * x))) := by
    funext x
    by_cases hx : (0 : ℝ) ≤ x <;> simp [hx, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [hstep, integral_indicator measurableSet_Ici]
  have hsplit : (∫ x : ℝ in Set.Ici (0 : ℝ), x * (c * Real.exp (-2 * x)) ∂volume) =
      c * ∫ x : ℝ in Set.Ici (0 : ℝ), x * Real.exp (-2 * x) ∂volume := by
    rw [show (fun x : ℝ => x * (c * Real.exp (-2 * x))) =
        fun x : ℝ => c * (x * Real.exp (-2 * x)) by funext x; ring]
    rw [integral_const_mul]
  rw [hsplit, integral_Ici_eq_integral_Ioi]
  have hxexp : (∫ x : ℝ in Set.Ioi (0 : ℝ), x * Real.exp (-2 * x) ∂volume) = 1 / 4 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 2)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    have hcongr : (∫ x : ℝ in Set.Ioi (0 : ℝ), x * Real.exp (-2 * x) ∂volume) =
        ∫ x : ℝ in Set.Ioi (0 : ℝ), x ^ ((2 : ℝ) - 1) * Real.exp (-(2 * x)) ∂volume := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [show ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
      rw [show -2 * x = -(2 * x) by ring]
    calc
      (∫ x : ℝ in Set.Ioi (0 : ℝ), x * Real.exp (-2 * x) ∂volume)
          = ∫ x : ℝ in Set.Ioi (0 : ℝ), x ^ ((2 : ℝ) - 1) * Real.exp (-(2 * x)) ∂volume := hcongr
      _ = (1 / 2) ^ 2 * Real.Gamma 2 := h
      _ = 1 / 4 := by
        have hG : Real.Gamma 2 = 1 := by
          simpa using Real.Gamma_nat_eq_factorial 1
        rw [hG]
        norm_num
  rw [hxexp]
  ring

private lemma measure12_univ_eq {c : ℝ} (hc : 0 < c) :
    measure12 c Set.univ = ENNReal.ofReal (c / 2) := by
  unfold measure12
  rw [withDensity_apply _ MeasurableSet.univ]
  rw [Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_density12 c)
    (ae_of_all _ (density12_nonneg hc))]
  rw [integral_density12]

private lemma expectation_measure12 {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, x ∂(measure12 c) = c / 4 := by
  unfold measure12
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_density12 c)
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  calc
    (∫ x : ℝ, (ENNReal.ofReal (density12 c x)).toReal • x ∂volume)
        = ∫ x : ℝ, density12 c x * x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [ENNReal.toReal_ofReal (density12_nonneg hc x), smul_eq_mul]
    _ = ∫ x : ℝ, x * density12 c x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = c / 4 := integral_x_density12 c

theorem p1_2 : p1_2_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isProbabilityMeasure_iff, measure12_univ_eq (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · rw [expectation_measure12 (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · intro c hc
    constructor
    · intro hprob
      have h1 : ENNReal.ofReal (c / 2) = 1 := by
        rw [← measure12_univ_eq hc, isProbabilityMeasure_iff.mp hprob]
      have h2 : c / 2 = 1 := ENNReal.ofReal_eq_one.mp h1
      linarith
    · intro hc2
      subst hc2
      rw [isProbabilityMeasure_iff, measure12_univ_eq (by norm_num : (0 : ℝ) < 2)]
      norm_num
  · intro c hc
    exact expectation_measure12 hc

end

end awesome_exams.ma212.final.y2020_spring.p1_2
