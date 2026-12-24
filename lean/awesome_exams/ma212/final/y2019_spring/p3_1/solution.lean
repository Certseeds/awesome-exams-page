module

public import awesome_exams.ma212.final.y2019_spring.p3_1.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2019_spring.p3_1

open MeasureTheory

public section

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

theorem p3_1 : p3_1_stmt := by
  classical
  have hμ :
      μ3_1 = ∑ p : Fin 4 × Bool,
        ENNReal.ofReal (jointProb p.1 p.2) • Measure.dirac p := by
    unfold μ3_1
    exact (Fintype.sum_prod_type (fun p : Fin 4 × Bool =>
      ENNReal.ofReal (jointProb p.1 p.2) • Measure.dirac p)).symm
  have hpos : ∀ p : Fin 4 × Bool, 0 ≤ jointProb p.1 p.2 := by
    rintro ⟨r, b⟩
    fin_cases r <;> cases b <;> norm_num [jointProb, routeProb, lateGiven]
  have hLate : μ3_1.real eventLate = 3 / 20 := by
    rw [hμ, weightedDirac_real_apply _ hpos]
    simp only [eventLate, Set.mem_setOf_eq]
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_four, jointProb, routeProb, lateGiven]
    norm_num
  have hInter : μ3_1.real (eventTrain ∩ eventLate) = 3 / 40 := by
    rw [hμ, weightedDirac_real_apply _ hpos]
    simp only [Set.mem_inter_iff, eventTrain, eventLate, Set.mem_setOf_eq]
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_four, jointProb, routeProb, lateGiven]
    norm_num
  refine ⟨hLate, hInter, ?_⟩
  unfold condTrainGivenLate
  rw [hLate, hInter]
  norm_num

end

end awesome_exams.ma212.final.y2019_spring.p3_1
