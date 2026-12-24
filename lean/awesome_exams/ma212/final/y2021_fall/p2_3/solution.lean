module

public import awesome_exams.ma212.final.y2021_fall.p2_3.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Separation.CompletelyRegular
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2021_fall.p2_3

open MeasureTheory ProbabilityTheory

public section

private lemma density23_eq_indicator (A : ℝ) :
    density23 A = (Set.Icc (1 : ℝ) 2).indicator (fun x => A * x ^ 2) +
      (Set.Ioo (2 : ℝ) 3).indicator (fun x => A * x) := by
  ext x
  unfold density23
  by_cases h1 : 1 ≤ x ∧ x ≤ 2
  · have h2 : ¬ (2 < x ∧ x < 3) := by intro h; linarith [h1.2, h.1]
    simp [h1, h2, Set.indicator]
  · by_cases h2 : 2 < x ∧ x < 3
    · simp [h1, h2, Set.indicator]
    · simp [h1, h2, Set.indicator]

private lemma density23_integrable (A : ℝ) : Integrable (density23 A) volume := by
  have hpt := density23_eq_indicator A
  rw [hpt]
  have hi1on : IntegrableOn (fun x : ℝ => A * x ^ 2) (Set.Icc (1 : ℝ) 2) volume := by
    exact (by fun_prop : Continuous (fun x : ℝ => A * x ^ 2)).continuousOn.integrableOn_Icc
  have hi2on : IntegrableOn (fun x : ℝ => A * x) (Set.Ioo (2 : ℝ) 3) volume := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioo]
    exact (by fun_prop : Continuous (fun x : ℝ => A * x)).continuousOn.integrableOn_Icc
  have hi1 : Integrable ((Set.Icc (1 : ℝ) 2).indicator (fun x => A * x ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 hi1on
  have hi2 : Integrable ((Set.Ioo (2 : ℝ) 3).indicator (fun x => A * x)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 hi2on
  exact hi1.add hi2

private lemma integral_density23 (A : ℝ) :
    ∫ x : ℝ, density23 A x = A * ((7 : ℝ) / 3 + (5 : ℝ) / 2) := by
  have hpt := density23_eq_indicator A
  rw [hpt]
  have hi1on : IntegrableOn (fun x : ℝ => A * x ^ 2) (Set.Icc (1 : ℝ) 2) volume := by
    exact (by fun_prop : Continuous (fun x : ℝ => A * x ^ 2)).continuousOn.integrableOn_Icc
  have hi2on : IntegrableOn (fun x : ℝ => A * x) (Set.Ioo (2 : ℝ) 3) volume := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioo]
    exact (by fun_prop : Continuous (fun x : ℝ => A * x)).continuousOn.integrableOn_Icc
  have hi1 : Integrable ((Set.Icc (1 : ℝ) 2).indicator (fun x => A * x ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 hi1on
  have hi2 : Integrable ((Set.Ioo (2 : ℝ) 3).indicator (fun x => A * x)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 hi2on
  simp only [Pi.add_apply]
  rw [integral_add hi1 hi2, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioo]
  have hI1 : ∫ x in Set.Icc (1 : ℝ) 2, A * x ^ 2 = A * ((7 : ℝ) / 3) := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hI2 : ∫ x in Set.Ioo (2 : ℝ) 3, A * x = A * ((5 : ℝ) / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3)]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  rw [hI1, hI2]
  ring

theorem p2_3 : p2_3_stmt := by
  intro A hnonneg
  have hint : Integrable (density23 A) volume := density23_integrable A
  have hintval : ∫ x : ℝ, density23 A x = A * ((7 : ℝ) / 3 + (5 : ℝ) / 2) :=
    integral_density23 A
  have hnn : 0 ≤ᵐ[volume] density23 A := ae_of_all _ hnonneg
  have hlin : ∫⁻ x : ℝ, ENNReal.ofReal (density23 A x) =
      ENNReal.ofReal (A * ((7 : ℝ) / 3 + (5 : ℝ) / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hintval]
  have hmuniv : (density23Measure A) Set.univ = ENNReal.ofReal (A * ((7 : ℝ) / 3 + (5 : ℝ) / 2)) := by
    unfold density23Measure
    rw [withDensity_apply _ MeasurableSet.univ]
    simpa using hlin
  have hA0 : 0 ≤ A := by
    have h1 := hnonneg 1
    have h1' : density23 A 1 = A := by simp [density23]
    linarith
  constructor
  · intro hprob
    have huniv : (density23Measure A) Set.univ = 1 := hprob.measure_univ
    rw [hmuniv, ENNReal.ofReal_eq_one] at huniv
    norm_num at huniv
    linarith
  · intro hA
    subst hA
    refine ⟨?_⟩
    rw [hmuniv]
    norm_num

end

end awesome_exams.ma212.final.y2021_fall.p2_3
