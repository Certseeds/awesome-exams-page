module

public import awesome_exams.ma212.midterm.y2025_spring.p3_3.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.style.openClassical false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_3

open MeasureTheory
open scoped Classical

@[expose] public section

private lemma weight33_nonneg (i j : Fin 3) : 0 ≤ weight33 i j := by
  unfold weight33
  split_ifs <;> norm_num

private lemma finset_sum_measure_apply {ι : Type*} (s : Finset ι)
    (μ : ι → Measure (Fin 3 × Fin 3)) (S : Set (Fin 3 × Fin 3)) :
    (Finset.sum s μ) S = Finset.sum s (fun p => μ p S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma measure33_apply (S : Set (Fin 3 × Fin 3)) :
    measure33 S = ∑ p : Fin 3 × Fin 3,
      if p ∈ S then ENNReal.ofReal (weight33 p.1 p.2) else 0 := by
  unfold measure33
  change (Finset.univ.sum (fun p : Fin 3 × Fin 3 =>
    ENNReal.ofReal (weight33 p.1 p.2) • Measure.dirac p)) S = _
  rw [finset_sum_measure_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [smul_apply, smul_eq_mul]
  by_cases hp : p ∈ S
  · simp [hp]
  · simp [hp]

private lemma measure33_real_apply (S : Set (Fin 3 × Fin 3)) :
    measure33.real S = ∑ p : Fin 3 × Fin 3,
      if p ∈ S then weight33 p.1 p.2 else 0 := by
  rw [measureReal_def, measure33_apply]
  rw [ENNReal.toReal_sum (by
    intro p _
    by_cases hp : p ∈ S
    · simp [hp]
    · simp [hp])]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∈ S
  · simp [hp, ENNReal.toReal_ofReal (weight33_nonneg p.1 p.2)]
  · simp [hp]

private lemma weight_sum : (∑ p : Fin 3 × Fin 3, weight33 p.1 p.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, weight33]
  norm_num

private lemma probJoint_eq_single (i j : Fin 3) :
    probJoint33 i j = weight33 i j := by
  unfold probJoint33
  rw [measure33_real_apply]
  simp only [Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single (i, j)]
  · rw [ite_eq_left ⟨rfl, rfl⟩]
  · intro p _ hp
    rw [ite_eq_right]
    intro h
    exact hp (Prod.ext h.1 h.2)
  · intro h
    simp at h

private lemma probX_eq_sum (i : Fin 3) :
    probX33 i = ∑ j : Fin 3, weight33 i j := by
  unfold probX33
  rw [measure33_real_apply]
  simp only [Set.mem_ofPred_eq]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    simp [ha]
  · intro hi
    simp at hi

private lemma probY_eq_sum (j : Fin 3) :
    probY33 j = ∑ i : Fin 3, weight33 i j := by
  unfold probY33
  rw [measure33_real_apply]
  simp only [Set.mem_ofPred_eq]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single j]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hj
    simp at hj

private lemma probZ_eq_sum (k : Fin 3) :
    probZ33 k = ∑ p : Fin 3 × Fin 3,
      if p.1.val + p.2.val = k.val then weight33 p.1 p.2 else 0 := by
  unfold probZ33
  rw [measure33_real_apply]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.1.val + p.2.val = k.val
  · have hmem : p ∈ {p : Fin 3 × Fin 3 | p.1.val + p.2.val = k.val} := by
      simpa using h
    simp [hmem, h]
  · have hmem : p ∉ {p : Fin 3 × Fin 3 | p.1.val + p.2.val = k.val} := by
      simpa using h
    simp [hmem, h]

private lemma probX_values :
    probX33 0 = 7 / 15 ∧ probX33 1 = 7 / 15 ∧ probX33 2 = 1 / 15 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [probX_eq_sum]; norm_num [Fin.sum_univ_three, weight33])

private lemma probY_values :
    probY33 0 = 1 / 3 ∧ probY33 1 = 8 / 15 ∧ probY33 2 = 2 / 15 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [probY_eq_sum]; norm_num [Fin.sum_univ_three, weight33])

private lemma probZ_zero : probZ33 0 = 1 / 15 := by
  rw [probZ_eq_sum, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, weight33]

private lemma probZ_one : probZ33 1 = 7 / 15 := by
  rw [probZ_eq_sum, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, weight33]

private lemma probZ_two : probZ33 2 = 7 / 15 := by
  rw [probZ_eq_sum, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, weight33]

theorem p3_3_1 : p3_3_1_stmt := by
  have hreal_univ : measure33.real Set.univ = 1 := by
    rw [measure33_real_apply]
    simp only [Set.mem_univ, ite_true]
    exact weight_sum
  have hprob : IsProbabilityMeasure measure33 := by
    rw [isProbabilityMeasure_iff_real]
    exact hreal_univ
  refine ⟨hprob, hreal_univ, ?_⟩
  intro i j
  exact probJoint_eq_single i j

theorem p3_3_2 : p3_3_2_stmt := by
  rcases probX_values with ⟨hX0, hX1, hX2⟩
  rcases probY_values with ⟨hY0, hY1, hY2⟩
  refine ⟨hX0, hX1, hX2, hY0, hY1, hY2, ?_⟩
  refine ⟨(1 : Fin 3), (1 : Fin 3), ?_⟩
  rw [probJoint_eq_single, hX1, hY1]
  norm_num [weight33]

theorem p3_3_3 : p3_3_3_stmt :=
  ⟨probZ_zero, probZ_one, probZ_two⟩

theorem p3_3 : p3_3_stmt := ⟨p3_3_1, p3_3_2, p3_3_3⟩

end

end awesome_exams.ma212.midterm.y2025_spring.p3_3
