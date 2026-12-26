module

public import awesome_exams.ma212.midterm.y2022_fall.p2_7.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_7

open MeasureTheory

@[expose] public section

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

private lemma weight27_nonneg (p : Fin 2 × Fin 2) : 0 ≤ weight27 p := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [weight27, pX27, pY27]

private lemma joint27_prob : IsProbabilityMeasure joint27 := by
  classical
  rw [isProbabilityMeasure_iff_real]
  change (∑ p : Fin 2 × Fin 2, ENNReal.ofReal (weight27 p) • Measure.dirac p).real
      Set.univ = 1
  rw [weightedDirac_real_apply _ weight27_nonneg Set.univ]
  simp only [Set.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, weight27, pX27, pY27]
  norm_num

private lemma joint27_margX (k : Fin 2) :
    joint27.real {p : Fin 2 × Fin 2 | p.1 = k} = pX27 k := by
  classical
  change (∑ p : Fin 2 × Fin 2, ENNReal.ofReal (weight27 p) • Measure.dirac p).real
      {p : Fin 2 × Fin 2 | p.1 = k} = pX27 k
  rw [weightedDirac_real_apply _ weight27_nonneg]
  simp only [Set.mem_ofPred_eq]
  rw [Fintype.sum_prod_type]
  fin_cases k <;> simp [Fin.sum_univ_two, weight27, pX27, pY27] <;> norm_num

private lemma joint27_margY (k : Fin 2) :
    joint27.real {p : Fin 2 × Fin 2 | p.2 = k} = pY27 k := by
  classical
  change (∑ p : Fin 2 × Fin 2, ENNReal.ofReal (weight27 p) • Measure.dirac p).real
      {p : Fin 2 × Fin 2 | p.2 = k} = pY27 k
  rw [weightedDirac_real_apply _ weight27_nonneg]
  simp only [Set.mem_ofPred_eq]
  rw [Fintype.sum_prod_type]
  fin_cases k <;> simp [Fin.sum_univ_two, weight27, pX27, pY27] <;> norm_num

theorem p2_7 : p2_7_stmt := by
  classical
  refine ⟨joint27_prob, joint27_margX, joint27_margY, ?_⟩
  change (∑ p : Fin 2 × Fin 2, ENNReal.ofReal (weight27 p) • Measure.dirac p).real
      {p : Fin 2 × Fin 2 | p.1 = p.2} = 5 / 9
  rw [weightedDirac_real_apply _ weight27_nonneg]
  simp only [Set.mem_ofPred_eq]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, weight27, pX27, pY27]
  norm_num

end

end awesome_exams.ma212.midterm.y2022_fall.p2_7
