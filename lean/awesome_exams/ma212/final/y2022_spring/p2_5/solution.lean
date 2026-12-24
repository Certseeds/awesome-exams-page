module

public import awesome_exams.ma212.final.y2022_spring.p2_5.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p2_5

open MeasureTheory ProbabilityTheory

public section

private lemma measurable_uniformPDF05 : Measurable uniformPDF05 := by
  unfold uniformPDF05
  exact Measurable.ite measurableSet_Ioo measurable_const measurable_const

private lemma uniformPDF05_nonneg (x : ℝ) : 0 ≤ uniformPDF05 x := by
  unfold uniformPDF05
  split_ifs <;> norm_num

theorem p2_5 : p2_5_stmt := by
  intro Ω _ P _ X Y hX hY hXY
  constructor
  · have hlaw := IndepFun.hasLaw_prod hX hY hXY
    rw [hlaw.map_eq]
    unfold uniformUnit05 jointLaw05
    have hf : Measurable (fun x : ℝ => ENNReal.ofReal (uniformPDF05 x)) :=
      Measurable.ennreal_ofReal measurable_uniformPDF05
    rw [prod_withDensity hf hf]
    rw [Measure.volume_eq_prod ℝ ℝ]
    have hdens : (fun p : ℝ × ℝ =>
          ENNReal.ofReal (uniformPDF05 p.1) * ENNReal.ofReal (uniformPDF05 p.2))
        = fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF05 p) := by
      ext p
      simp only [jointPDF05]
      exact (ENNReal.ofReal_mul (uniformPDF05_nonneg p.1)).symm
    rw [hdens]
  · norm_num [jointPDF05, uniformPDF05]

end

end awesome_exams.ma212.final.y2022_spring.p2_5
