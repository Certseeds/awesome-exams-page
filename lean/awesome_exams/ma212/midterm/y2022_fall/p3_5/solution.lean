module

public import awesome_exams.ma212.midterm.y2022_fall.p3_5.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_5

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

private lemma weight35_nonneg (p : Fin 3 × Fin 2) : 0 ≤ weight35 p := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [weight35, pX35, pY35]

private lemma joint35_real_set (s : Set (Fin 3 × Fin 2)) [DecidablePred (· ∈ s)] :
    joint35.real s = ∑ p : Fin 3 × Fin 2, if p ∈ s then weight35 p else 0 := by
  unfold joint35
  exact weightedDirac_real_apply _ weight35_nonneg s

private lemma joint35_eval (s : Set (Fin 3 × Fin 2)) (v : ℝ)
    [DecidablePred (· ∈ s)]
    (h : (∑ p : Fin 3 × Fin 2, if p ∈ s then weight35 p else 0) = v) :
    joint35.real s = v := by
  rw [joint35_real_set, h]

private lemma joint35_prob : IsProbabilityMeasure joint35 := by
  classical
  rw [isProbabilityMeasure_iff_real]
  rw [joint35_real_set Set.univ]
  simp only [Set.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, Fin.sum_univ_two, weight35, pX35, pY35]
  norm_num

theorem p3_5_1 : p3_5_1_stmt := by
  classical
  refine ⟨joint35_prob, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply joint35_eval
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, weight35, pX35, pY35]
    norm_num

private lemma sumLaw35_real_singleton (k : ℕ) :
    sumLaw35.real ({k} : Set ℕ) =
      ∑ p : Fin 3 × Fin 2,
        if (p.1 : ℕ) + (p.2 : ℕ) = k then weight35 p else 0 := by
  classical
  unfold sumLaw35
  rw [map_measureReal_apply (Measurable.of_discrete) (measurableSet_singleton k)]
  rw [joint35_real_set]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]

theorem p3_5_2 : p3_5_2_stmt := by
  classical
  haveI : IsProbabilityMeasure joint35 := joint35_prob
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sumLaw35
    infer_instance
  · rw [sumLaw35_real_singleton 0]
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, weight35, pX35, pY35]
    norm_num
  · rw [sumLaw35_real_singleton 1]
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, weight35, pX35, pY35]
    norm_num
  · rw [sumLaw35_real_singleton 2]
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, weight35, pX35, pY35]
    norm_num
  · rw [sumLaw35_real_singleton 3]
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, weight35, pX35, pY35]
    norm_num
  · intro k hk
    rw [sumLaw35_real_singleton k]
    have hne : ∀ p : Fin 3 × Fin 2, (p.1 : ℕ) + (p.2 : ℕ) ≠ k := by
      rintro ⟨i, j⟩
      have hi : (i : ℕ) < 3 := i.isLt
      have hj : (j : ℕ) < 2 := j.isLt
      omega
    simp [hne]

theorem p3_5 : p3_5_stmt := ⟨p3_5_1, p3_5_2⟩

end

end awesome_exams.ma212.midterm.y2022_fall.p3_5
