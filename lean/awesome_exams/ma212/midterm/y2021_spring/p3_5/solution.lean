module

public import awesome_exams.ma212.midterm.y2021_spring.p3_5.statement
import Aesop.Main
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false
set_option linter.style.openClassical false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_5

open MeasureTheory
open Classical

@[expose] public section

private lemma weight35_nonneg (p : Fin 2 × Fin 2) : 0 ≤ weight35 p := by
  unfold weight35
  split_ifs <;> norm_num

private lemma joint35_real_apply (S : Set (Fin 2 × Fin 2)) :
    joint35.real S = ∑ p : Fin 2 × Fin 2, if p ∈ S then weight35 p else 0 := by
  unfold joint35
  rw [← Measure.sum_fintype, Measure.real_def, Measure.sum_apply _ (by measurability),
    tsum_fintype]
  rw [ENNReal.toReal_sum]
  · have hterm : ∀ p : Fin 2 × Fin 2,
        (((ENNReal.ofReal (weight35 p) • Measure.dirac p) S).toReal) =
          if p ∈ S then weight35 p else 0 := by
      intro p
      rw [smul_apply, Measure.dirac_apply, smul_eq_mul]
      by_cases h : p ∈ S
      · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one,
          ENNReal.toReal_ofReal (weight35_nonneg p), ite_eq_left h]
      · rw [Set.indicator_of_notMem h, mul_zero, ite_eq_right h, ENNReal.toReal_zero]
    simp_rw [hterm]
  · intro p _
    rw [smul_apply, Measure.dirac_apply, smul_eq_mul]
    by_cases h : p ∈ S
    · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      exact ENNReal.ofReal_ne_top
    · rw [Set.indicator_of_notMem h, mul_zero]
      simp

private lemma joint35_real_singleton (i j : Fin 2) :
    joint35.real {p : Fin 2 × Fin 2 | p.1 = i ∧ p.2 = j} = weight35 (i, j) := by
  rw [joint35_real_apply]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp
    have hnot : p ∉ {q : Fin 2 × Fin 2 | q.1 = i ∧ q.2 = j} := by
      simp only [Set.mem_ofPred_eq]
      rintro ⟨h1, h2⟩
      exact hp (Prod.ext h1 h2)
    simp [hnot]
  · intro h
    simp at h

private lemma joint35_prob : IsProbabilityMeasure joint35 := by
  rw [isProbabilityMeasure_iff_real]
  rw [joint35_real_apply, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, weight35]
  norm_num

private lemma joint35_real_X_zero : joint35.real {p : Fin 2 × Fin 2 | p.1 = 0} = 1 / 3 := by
  rw [joint35_real_apply, Fintype.sum_prod_type]
  simp [weight35]
  norm_num

private lemma joint35_real_X_one : joint35.real {p : Fin 2 × Fin 2 | p.1 = 1} = 2 / 3 := by
  rw [joint35_real_apply, Fintype.sum_prod_type]
  simp [weight35]
  norm_num

private lemma joint35_real_Y_zero : joint35.real {p : Fin 2 × Fin 2 | p.2 = 0} = 1 / 2 := by
  rw [joint35_real_apply, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, weight35]
  norm_num

private lemma joint35_real_Y_one : joint35.real {p : Fin 2 × Fin 2 | p.2 = 1} = 1 / 2 := by
  rw [joint35_real_apply, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, weight35]
  norm_num

private lemma joint35_real_univ : joint35.real Set.univ = 1 := by
  rw [joint35_real_apply, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, weight35]
  norm_num

private lemma cdfX_zero (x : ℝ) (hx : x < 0) :
    joint35.real {p : Fin 2 × Fin 2 | xVal35 p ≤ x} = 0 := by
  have hset : {p : Fin 2 × Fin 2 | xVal35 p ≤ x} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    unfold xVal35
    split_ifs <;> linarith
  rw [hset]
  simp

private lemma cdfX_one (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    joint35.real {p : Fin 2 × Fin 2 | xVal35 p ≤ x} = 1 / 3 := by
  have hset : {p : Fin 2 × Fin 2 | xVal35 p ≤ x} = {p | p.1 = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    unfold xVal35
    split_ifs with h
    · constructor
      · intro _
        exact h
      · intro _
        exact hx0
    · constructor
      · intro hle
        linarith
      · intro hp
        exact absurd hp h
  rw [hset, joint35_real_X_zero]

private lemma cdfX_top (x : ℝ) (hx : ¬ x < 1) :
    joint35.real {p : Fin 2 × Fin 2 | xVal35 p ≤ x} = 1 := by
  have hx1 : (1 : ℝ) ≤ x := le_of_not_gt hx
  have hset : {p : Fin 2 × Fin 2 | xVal35 p ≤ x} = Set.univ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    unfold xVal35
    split_ifs <;> linarith
  rw [hset, joint35_real_univ]

private lemma cdfY_zero (y : ℝ) (hy : y < 1) :
    joint35.real {p : Fin 2 × Fin 2 | yVal35 p ≤ y} = 0 := by
  have hset : {p : Fin 2 × Fin 2 | yVal35 p ≤ y} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    unfold yVal35
    split_ifs <;> linarith
  rw [hset]
  simp

private lemma cdfY_mid (y : ℝ) (hy0 : 1 ≤ y) (hy1 : y < 2) :
    joint35.real {p : Fin 2 × Fin 2 | yVal35 p ≤ y} = 1 / 2 := by
  have hset : {p : Fin 2 × Fin 2 | yVal35 p ≤ y} = {p | p.2 = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    unfold yVal35
    split_ifs with h
    · constructor
      · intro _
        exact h
      · intro _
        exact hy0
    · constructor
      · intro hle
        linarith
      · intro hp
        exact absurd hp h
  rw [hset, joint35_real_Y_zero]

private lemma cdfY_top (y : ℝ) (hy : ¬ y < 2) :
    joint35.real {p : Fin 2 × Fin 2 | yVal35 p ≤ y} = 1 := by
  have hy2 : (2 : ℝ) ≤ y := le_of_not_gt hy
  have hset : {p : Fin 2 × Fin 2 | yVal35 p ≤ y} = Set.univ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    unfold yVal35
    split_ifs <;> linarith
  rw [hset, joint35_real_univ]

theorem p3_5 : p3_5_stmt := by
  refine ⟨joint35_prob, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx0 : x < 0
    · rw [cdfX_zero x hx0]
      unfold cdfX35
      rw [ite_eq_left hx0]
    · by_cases hx1 : x < 1
      · rw [cdfX_one x (le_of_not_gt hx0) hx1]
        unfold cdfX35
        rw [ite_eq_right hx0, ite_eq_left hx1]
      · rw [cdfX_top x hx1]
        unfold cdfX35
        rw [ite_eq_right hx0, ite_eq_right hx1]
  · intro y
    by_cases hy0 : y < 1
    · rw [cdfY_zero y hy0]
      unfold cdfY35
      rw [ite_eq_left hy0]
    · by_cases hy1 : y < 2
      · rw [cdfY_mid y (le_of_not_gt hy0) hy1]
        unfold cdfY35
        rw [ite_eq_right hy0, ite_eq_left hy1]
      · rw [cdfY_top y hy1]
        unfold cdfY35
        rw [ite_eq_right hy0, ite_eq_right hy1]
  · rw [joint35_real_singleton]
    simp [weight35]
  · rw [joint35_real_singleton]
    simp [weight35]
  · rw [joint35_real_singleton]
    simp [weight35]
  · rw [joint35_real_singleton]
    simp [weight35]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [joint35_real_singleton, joint35_real_X_zero, joint35_real_Y_zero]
      norm_num [weight35]
    · rw [joint35_real_singleton, joint35_real_X_zero, joint35_real_Y_one]
      norm_num [weight35]
    · rw [joint35_real_singleton, joint35_real_X_one, joint35_real_Y_zero]
      norm_num [weight35]
    · rw [joint35_real_singleton, joint35_real_X_one, joint35_real_Y_one]
      norm_num [weight35]
  · intro i
    unfold condProb35
    have hset : {p : Fin 2 × Fin 2 | p.1 = i ∧ p.2 = 0} ∩
        {p : Fin 2 × Fin 2 | p.2 = 0} =
        {p : Fin 2 × Fin 2 | p.1 = i ∧ p.2 = 0} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [hset, joint35_real_singleton, joint35_real_Y_zero]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [joint35_real_X_zero]
      norm_num [weight35]
    · rw [joint35_real_X_one]
      norm_num [weight35]
  · unfold condProb35
    have hset : {p : Fin 2 × Fin 2 | p.1 = (0 : Fin 2) ∧ p.2 = 0} ∩
        {p : Fin 2 × Fin 2 | p.2 = 0} =
        {p : Fin 2 × Fin 2 | p.1 = (0 : Fin 2) ∧ p.2 = 0} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [hset, joint35_real_singleton, joint35_real_Y_zero]
    norm_num [weight35]
  · unfold condProb35
    have hset : {p : Fin 2 × Fin 2 | p.1 = (1 : Fin 2) ∧ p.2 = 0} ∩
        {p : Fin 2 × Fin 2 | p.2 = 0} =
        {p : Fin 2 × Fin 2 | p.1 = (1 : Fin 2) ∧ p.2 = 0} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [hset, joint35_real_singleton, joint35_real_Y_zero]
    norm_num [weight35]

end

end awesome_exams.ma212.midterm.y2021_spring.p3_5
