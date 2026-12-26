module

public import awesome_exams.ma212.midterm.y2021_spring.p1_3.statement
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_3

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

theorem p1_3 : p1_3_stmt := by
  have hP : IsProbabilityMeasure normalPair13 := by
    unfold normalPair13
    infer_instance
  refine ⟨hP, ?_⟩
  let P : Measure (ℝ × ℝ) := normalPair13
  haveI : IsProbabilityMeasure P := hP
  let X : (ℝ × ℝ) → ℝ := fun p => p.1
  let Y : (ℝ × ℝ) → ℝ := fun p => p.2
  have hX : HasLaw X (gaussianReal (0 : ℝ) (4 : ℝ≥0)) P := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    unfold P normalPair13
    exact measurePreserving_fst.map_eq
  have hY : HasLaw Y (gaussianReal (1 : ℝ) (4 : ℝ≥0)) P := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    unfold P normalPair13
    exact measurePreserving_snd.map_eq
  have hIndep : IndepFun X Y P := by
    have h := indepFun_prod (μ := gaussianReal (0 : ℝ) (4 : ℝ≥0))
      (ν := gaussianReal (1 : ℝ) (4 : ℝ≥0))
      (X := id) (Y := id) measurable_id measurable_id
    simpa [P, normalPair13, X, Y, Function.comp_def] using h
  have hYneg : HasLaw (fun p : ℝ × ℝ => -Y p) (gaussianReal (-1 : ℝ) (4 : ℝ≥0)) P := by
    have h := gaussianReal_neg hY
    simpa [Y, Pi.neg_def] using h
  have hIndepNeg : IndepFun X (fun p : ℝ × ℝ => -Y p) P := by
    have h := hIndep.neg_right
    simpa [Pi.neg_def] using h
  have hLaw : P.map (fun p : ℝ × ℝ => p.1 - p.2) = gaussianReal (-1) 8 := by
    have h := gaussianReal_add_gaussianReal_of_indepFun
      (m₁ := (0 : ℝ)) (m₂ := (-1 : ℝ)) (v₁ := (4 : ℝ≥0)) (v₂ := (4 : ℝ≥0))
      hIndepNeg hX hYneg
    have hmean : (0 : ℝ) + (-1) = -1 := by norm_num
    have hvar : (4 : ℝ≥0) + 4 = 8 := by norm_num
    rw [hmean, hvar] at h
    have hfun : (fun p : ℝ × ℝ => p.1 - p.2) =
        X + (fun p : ℝ × ℝ => -Y p) := by
      funext p
      rfl
    rwa [hfun]
  simpa [diffLaw13, P] using hLaw

end

end awesome_exams.ma212.midterm.y2021_spring.p1_3
