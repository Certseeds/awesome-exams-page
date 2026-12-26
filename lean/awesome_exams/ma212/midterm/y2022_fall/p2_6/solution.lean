module

public import awesome_exams.ma212.midterm.y2022_fall.p2_6.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_6

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

private lemma lawX26_prob : IsProbabilityMeasure lawX26 := by
  unfold lawX26
  infer_instance

private lemma lawY26_prob : IsProbabilityMeasure lawY26 := by
  haveI : IsProbabilityMeasure lawX26 := lawX26_prob
  unfold lawY26
  infer_instance

private lemma lawY26_eq : lawY26 = gaussianReal (2 : ℝ) (9 : ℝ≥0) := by
  have h1' : lawX26.map (fun x : ℝ => -3 * x) =
      gaussianReal (0 : ℝ) (9 : ℝ≥0) := by
    change (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun x : ℝ => -3 * x) =
      gaussianReal (0 : ℝ) (9 : ℝ≥0)
    rw [gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-3)]
    rw [gaussianReal_ext_iff]
    constructor
    · norm_num
    · apply NNReal.eq
      change ((-3 : ℝ) ^ 2) * 1 = 9
      norm_num
  have h2 : (lawX26.map (fun x : ℝ => -3 * x)).map (fun y : ℝ => y + 2) =
      gaussianReal (0 + 2 : ℝ) (9 : ℝ≥0) := by
    rw [h1']
    simpa using gaussianReal_map_add_const (μ := (0 : ℝ)) (v := (9 : ℝ≥0)) (2 : ℝ)
  calc lawY26
      = lawX26.map ((fun y : ℝ => y + 2) ∘ (fun x : ℝ => -3 * x)) := by
        unfold lawY26
        congr 1
    _ = (lawX26.map (fun x : ℝ => -3 * x)).map (fun y : ℝ => y + 2) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
    _ = gaussianReal (2 : ℝ) (9 : ℝ≥0) := by
        simpa using h2

theorem p2_6 : p2_6_stmt :=
  ⟨lawX26_prob, lawY26_prob, lawY26_eq⟩

end

end awesome_exams.ma212.midterm.y2022_fall.p2_6
