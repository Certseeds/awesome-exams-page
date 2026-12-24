module

public import awesome_exams.ma212.final.y2023_spring.p2_2.statement
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2023_spring.p2_2

open MeasureTheory

public section

private lemma coinWeight22_nonneg (ω : Bool × Bool × Bool) : 0 ≤ coinWeight22 ω := by
  unfold coinWeight22
  split_ifs <;> norm_num

private lemma coinMeasure22_apply (s : Set (Bool × Bool × Bool)) :
    coinMeasure22 s = ENNReal.ofReal (∑ ω, s.indicator coinWeight22 ω) := by
  unfold coinMeasure22
  rw [← Measure.sum_fintype, Measure.sum_apply _ (MeasurableSet.of_discrete), tsum_fintype]
  trans ∑ ω : Bool × Bool × Bool, ENNReal.ofReal (s.indicator coinWeight22 ω)
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases h : ω ∈ s
    · simp [h, Set.indicator]
    · simp [h, Set.indicator]
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => by
      by_cases h : ω ∈ s <;> simp [Set.indicator, h, coinWeight22_nonneg])]

private lemma coinMeasure22_real_apply (s : Set (Bool × Bool × Bool)) :
    coinMeasure22.real s = ∑ ω, s.indicator coinWeight22 ω := by
  rw [measureReal_def, coinMeasure22_apply]
  rw [ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun ω _ => by
    by_cases h : ω ∈ s <;> simp [Set.indicator, h, coinWeight22_nonneg]

private lemma sum_univ_weights :
    (∑ ω : Bool × Bool × Bool, coinWeight22 ω) = 1 := by
  simp [Fintype.sum_prod_type, coinWeight22]
  norm_num

private lemma sum_bothHeads :
    (∑ ω : Bool × Bool × Bool, eventBothHeads22.indicator coinWeight22 ω) = 5 / 8 := by
  simp [Fintype.sum_prod_type, Set.indicator, eventBothHeads22, coinWeight22]
  norm_num

private lemma sum_bothHeads_biased :
    (∑ ω : Bool × Bool × Bool,
        (eventBothHeads22 ∩ eventBiased22).indicator coinWeight22 ω) = 1 / 2 := by
  simp [Fintype.sum_prod_type, Set.indicator, eventBothHeads22, eventBiased22, coinWeight22]

theorem p2_2 : p2_2_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    rw [coinMeasure22_apply]
    have : (∑ ω : Bool × Bool × Bool,
        (Set.univ : Set (Bool × Bool × Bool)).indicator coinWeight22 ω) = 1 := by
      simpa using sum_univ_weights
    rw [this, ENNReal.ofReal_one]
  · rw [coinMeasure22_real_apply, sum_bothHeads]
  · rw [coinMeasure22_real_apply, sum_bothHeads_biased]
  · rw [coinMeasure22_real_apply, coinMeasure22_real_apply,
      sum_bothHeads_biased, sum_bothHeads]
    norm_num

end

end awesome_exams.ma212.final.y2023_spring.p2_2
