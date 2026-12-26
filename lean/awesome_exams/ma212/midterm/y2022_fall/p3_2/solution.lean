module

public import awesome_exams.ma212.midterm.y2022_fall.p3_2.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_2

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma uniformOfFinset_prob {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset α) (hs : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  rw [isProbabilityMeasure_iff, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  have hne : (s.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hs
  have htop : (s.card : ℝ≥0∞) ≠ ∞ := by simp
  rw [ENNReal.div_eq_inv_mul, ENNReal.inv_mul_cancel hne htop]

private instance decBox1BallRed32 : DecidablePred (fun ω : State32 => box1BallRed32 ω) :=
  fun ω => by
    unfold box1BallRed32 box1Red32
    infer_instance

private instance decFinalRed32 : DecidablePred (fun ω : State32 => finalRed32 ω) :=
  fun ω => by
    unfold finalRed32 box1BallRed32 box2BallRed32 box1Red32 box2Red32
    infer_instance

private instance decBox1AndFinal : DecidablePred
    (fun ω : State32 => box1BallRed32 ω ∧ finalRed32 ω) :=
  fun ω => by
    unfold box1BallRed32 finalRed32 box2BallRed32 box1Red32 box2Red32
    infer_instance

private lemma spaceMeasure32_prob : IsProbabilityMeasure spaceMeasure32 := by
  unfold spaceMeasure32
  exact uniformOfFinset_prob _ Finset.univ_nonempty

private lemma spaceMeasure32_real_pred (p : State32 → Prop) [DecidablePred p] (n : ℕ)
    (h : (Finset.univ.filter p).card = n) :
    spaceMeasure32.real {ω : State32 | p ω} = (n : ℝ) / 12 := by
  unfold spaceMeasure32
  rw [measureReal_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_ofPred_eq]
  have huniv : (Finset.univ : Finset State32).card = 12 := by decide
  rw [h, huniv]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  norm_num

theorem p3_2_1 : p3_2_1_stmt := by
  refine ⟨spaceMeasure32_prob, ?_⟩
  simpa using spaceMeasure32_real_pred (fun ω : State32 => finalRed32 ω) 7 (by decide)

theorem p3_2_2 : p3_2_2_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · have h := spaceMeasure32_real_pred (fun ω : State32 => box1BallRed32 ω) 8 (by decide)
    rw [h]
    norm_num
  · have h := spaceMeasure32_real_pred
        (fun ω : State32 => box1BallRed32 ω ∧ finalRed32 ω) 6 (by decide)
    rw [h]
    norm_num
  · unfold condProb32
    have hset : {ω : State32 | box1BallRed32 ω} ∩ {ω : State32 | finalRed32 ω} =
        {ω : State32 | box1BallRed32 ω ∧ finalRed32 ω} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hset]
    have h1 := spaceMeasure32_real_pred
      (fun ω : State32 => box1BallRed32 ω ∧ finalRed32 ω) 6 (by decide)
    have h2 := spaceMeasure32_real_pred (fun ω : State32 => finalRed32 ω) 7 (by decide)
    rw [h1, h2]
    norm_num

theorem p3_2 : p3_2_stmt := ⟨p3_2_1, p3_2_2⟩

end

end awesome_exams.ma212.midterm.y2022_fall.p3_2
