module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_5.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_5

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma pmfWeight25_nonneg (ω : Bool × Bool) : 0 ≤ pmfWeight25 ω := by
  unfold pmfWeight25
  split_ifs <;> norm_num

private lemma jointMeasure25_prob : IsProbabilityMeasure jointMeasure25 := by
  rw [isProbabilityMeasure_iff_real]
  unfold jointMeasure25
  rw [measureReal_def, sum_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_ofReal (pmfWeight25_nonneg _)]
    rw [Fintype.sum_prod_type]
    simp [pmfWeight25]
    norm_num
  · intro ω _
    exact ne_of_lt ENNReal.ofReal_lt_top

theorem p2_5 : p2_5_stmt := by
  refine ⟨jointMeasure25_prob, ?_⟩
  unfold cdf25
  have hset : {ω : Bool × Bool | xVal25 ω ≤ (1 / 2 : ℝ) ∧ yVal25 ω ≤ (1 : ℝ)} =
      {ω : Bool × Bool | ω.1 = false} := by
    ext ω
    rcases ω with ⟨b1, b2⟩
    cases b1 <;> cases b2 <;> norm_num [xVal25, yVal25]
  rw [hset]
  unfold jointMeasure25
  rw [measureReal_def, sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [ENNReal.toReal_sum]
  · rw [Fintype.sum_prod_type]
    simp [pmfWeight25]
    norm_num
  · intro ω _
    rcases ω with ⟨b1, b2⟩
    cases b1 <;> cases b2 <;> simp

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_5
