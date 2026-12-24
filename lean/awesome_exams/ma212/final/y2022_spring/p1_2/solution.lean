module

public import awesome_exams.ma212.final.y2022_spring.p1_2.statement
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p1_2

open MeasureTheory ProbabilityTheory
open scoped NNReal

public section

theorem p1_2 : p1_2_stmt := by
  intro Ω _ P _ X Y hX hY hXY
  have h3X : HasLaw (fun ω => 3 * X ω) (gaussianReal 6 (9 : ℝ≥0)) P := by
    have h := gaussianReal_const_mul hX 3
    convert h using 2
    norm_num
    exact NNReal.eq (by norm_num)
  have h2Y : HasLaw (fun ω => 2 * Y ω) (gaussianReal (-2) (4 : ℝ≥0)) P := by
    have h := gaussianReal_const_mul hY 2
    convert h using 2
    norm_num
    exact NNReal.eq (by norm_num)
  have hm2Y : HasLaw (fun ω => -(2 * Y ω)) (gaussianReal 2 (4 : ℝ≥0)) P := by
    have h := gaussianReal_neg h2Y
    convert h using 2 <;> norm_num
  have hind : IndepFun (fun ω => 3 * X ω) (fun ω => -(2 * Y ω)) P := by
    have h := hXY.comp (φ := fun x : ℝ => 3 * x) (ψ := fun y : ℝ => -(2 * y))
      (by fun_prop) (by fun_prop)
    simpa [Function.comp_def] using h
  have hsum : HasLaw (fun ω => 3 * X ω + -(2 * Y ω)) (gaussianReal 8 (13 : ℝ≥0)) P := by
    have h := hind.hasLaw_add h3X hm2Y
    rw [gaussianReal_conv_gaussianReal] at h
    convert h using 2 <;> norm_num
  have hZ : HasLaw (fun ω => (3 * X ω + -(2 * Y ω)) - 6) (gaussianReal 2 (13 : ℝ≥0)) P := by
    have h := gaussianReal_sub_const hsum 6
    convert h using 2 <;> norm_num
  convert hZ using 1
  ext ω
  simp only [linearComb12]
  ring

end

end awesome_exams.ma212.final.y2022_spring.p1_2
