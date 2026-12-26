module

public import awesome_exams.ma212.midterm.y2021_spring.p2_5.statement
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

theorem p2_5 : p2_5_stmt := by
  haveI hXprob : IsProbabilityMeasure lawX25 := by
    unfold lawX25
    infer_instance
  constructor
  · unfold lawY25
    infer_instance
  · have h1 : (gaussianReal (-3 : ℝ) (25 : ℝ≥0)).map (· + 3) =
        gaussianReal (0 : ℝ) (25 : ℝ≥0) := by
      simpa using gaussianReal_map_add_const (μ := (-3 : ℝ)) (v := (25 : ℝ≥0)) (3 : ℝ)
    have h2 : (gaussianReal (0 : ℝ) (25 : ℝ≥0)).map (fun y : ℝ => -2 * y) =
        gaussianReal ((-2) * 0) (.mk ((-2) ^ 2) (sq_nonneg _) * (25 : ℝ≥0)) :=
      gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (25 : ℝ≥0)) (-2)
    have hg : gaussianReal ((-2) * (0 : ℝ))
        (.mk ((-2) ^ 2) (sq_nonneg _) * (25 : ℝ≥0)) =
        gaussianReal (0 : ℝ) (100 : ℝ≥0) := by
      rw [gaussianReal_ext_iff]
      constructor
      · norm_num
      · apply NNReal.eq
        push_cast
        norm_num
    calc lawY25
        = lawX25.map (fun x : ℝ => -2 * (x + 3)) := rfl
      _ = lawX25.map ((fun y : ℝ => -2 * y) ∘ (fun x : ℝ => x + 3)) := by rfl
      _ = (lawX25.map (fun x : ℝ => x + 3)).map (fun y : ℝ => -2 * y) := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]
      _ = ((gaussianReal (-3 : ℝ) (25 : ℝ≥0)).map (fun x : ℝ => x + 3)).map
            (fun y : ℝ => -2 * y) := by
          unfold lawX25
          rfl
      _ = (gaussianReal (0 : ℝ) (25 : ℝ≥0)).map (fun y : ℝ => -2 * y) := by rw [h1]
      _ = gaussianReal ((-2) * 0) (.mk ((-2) ^ 2) (sq_nonneg _) * (25 : ℝ≥0)) := h2
      _ = gaussianReal (0 : ℝ) (100 : ℝ≥0) := hg

end

end awesome_exams.ma212.midterm.y2021_spring.p2_5
