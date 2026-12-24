module

public import awesome_exams.ma212.final.y2019_spring.p1_3.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2019_spring.p1_3

open MeasureTheory
open scoped NNReal

public section

private lemma gaussianReal_integrable_id (μ : ℝ) (v : ℝ≥0) :
    Integrable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal μ v) := by
  have hmem : MemLp (id : ℝ → ℝ) 1 (ProbabilityTheory.gaussianReal μ v) := by
    simpa using ProbabilityTheory.memLp_id_gaussianReal (μ := μ) (v := v) (p := (1 : ℝ≥0))
  exact hmem.integrable (by simp)

private lemma sampleMean_integral (n : ℕ) (hn : 0 < n) (μ : ℝ) (v : ℝ≥0) :
    ∫ ω : Fin n → ℝ, sampleMean n ω ∂(sampleLaw n μ v) = μ := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold sampleMean sampleLaw
  rw [MeasureTheory.integral_const_mul]
  have hsumint : ∫ ω : Fin n → ℝ, (∑ i : Fin n, ω i)
      ∂(Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal μ v)) = (n : ℝ) * μ := by
    rw [MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin n)) ?_]
    · simp only [MeasureTheory.integral_eval, ProbabilityTheory.integral_id_gaussianReal]
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro i _
      exact MeasureTheory.integrable_eval (gaussianReal_integrable_id μ v)
  rw [hsumint]
  field_simp [hnR.ne']

private lemma sampleSum_variance (n : ℕ) (μ : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.variance (fun ω : Fin n → ℝ => ∑ i : Fin n, ω i)
      (sampleLaw n μ v) = (n : ℝ) * (v : ℝ) := by
  unfold sampleLaw
  have hfun : (fun ω : Fin n → ℝ => ∑ i : Fin n, ω i) =
      (∑ i : Fin n, fun ω : Fin n → ℝ => (id : ℝ → ℝ) (ω i)) := by
    funext ω
    simp [Finset.sum_apply]
  rw [hfun]
  rw [ProbabilityTheory.variance_sum_pi
    (X := fun _ : Fin n => id)
    (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal μ v)]
  · simp [ProbabilityTheory.variance_id_gaussianReal, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  · intro i
    simpa using ProbabilityTheory.memLp_id_gaussianReal (μ := μ) (v := v) (p := (2 : ℝ≥0))

private lemma sampleMean_variance (n : ℕ) (hn : 0 < n) (μ : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.variance (sampleMean n) (sampleLaw n μ v) = (v : ℝ) / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold sampleMean
  rw [ProbabilityTheory.variance_const_mul]
  change (1 / (n : ℝ)) ^ 2 *
      ProbabilityTheory.variance (fun ω : Fin n → ℝ => ∑ i : Fin n, ω i) (sampleLaw n μ v) =
    (v : ℝ) / (n : ℝ)
  rw [sampleSum_variance]
  field_simp [hnR.ne']

theorem p1_3 : p1_3_stmt := by
  intro n hn μ v
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact ⟨sampleMean_integral n hn μ v, sampleMean_variance n hn μ v⟩

end

end awesome_exams.ma212.final.y2019_spring.p1_3
