module

public import awesome_exams.ma212.midterm.y2022_fall.p1_5.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_5

open MeasureTheory

@[expose] public section

private lemma weight15_nonneg (p : Fin 4 × Fin 3) : 0 ≤ weight15 p := by
  unfold weight15
  positivity

private lemma weightedDirac_real_apply {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (w : α → ℝ) (hw : ∀ p, 0 ≤ w p) (s : Set α)
    [DecidablePred (· ∈ s)] :
    (∑ p : α, ENNReal.ofReal (w p) • Measure.dirac p).real s =
      ∑ p : α, if p ∈ s then w p else 0 := by
  rw [← Measure.sum_fintype]
  rw [measureReal_def, Measure.sum_apply _ (MeasurableSet.of_discrete), tsum_fintype]
  trans (∑ p : α, ENNReal.ofReal (if p ∈ s then w p else 0)).toReal
  · congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases h : p ∈ s
    · simp [h]
    · simp [h]
  · rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p ∈ s
      · simp [h, ENNReal.toReal_ofReal (hw p)]
      · simp [h]
    · intro p _
      by_cases h : p ∈ s
      · simp [h]
      · simp [h]

private lemma joint15_prob : IsProbabilityMeasure joint15 := by
  classical
  rw [isProbabilityMeasure_iff_real]
  change (∑ p : Fin 4 × Fin 3, ENNReal.ofReal (weight15 p) • Measure.dirac p).real
      Set.univ = 1
  rw [weightedDirac_real_apply _ weight15_nonneg Set.univ]
  simp only [Set.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, weight15]
  norm_num

theorem p1_5 : p1_5_stmt := by
  classical
  have hprob := joint15_prob
  refine ⟨hprob, probReal_univ, ?_⟩
  change (∑ p : Fin 4 × Fin 3, ENNReal.ofReal (weight15 p) • Measure.dirac p).real
      {p : Fin 4 × Fin 3 | xVal15 p > yVal15 p} = 3 / 5
  rw [weightedDirac_real_apply _ weight15_nonneg]
  simp only [Set.mem_ofPred_eq]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, xVal15, yVal15, weight15]
  norm_num

end

end awesome_exams.ma212.midterm.y2022_fall.p1_5
