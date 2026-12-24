module

public import awesome_exams.ma212.final.y2022_spring.p2_4.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p2_4

open MeasureTheory ProbabilityTheory

public section

private lemma law24_Iio_zero : law24 (Set.Iio (-1 : ℝ)) = 0 := by
  unfold law24
  rw [withDensity_apply_eq_zero (f := fun x : ℝ => ENNReal.ofReal (pdf24 x))]
  · have hset : {x : ℝ | ENNReal.ofReal (pdf24 x) ≠ 0} ∩ Set.Iio (-1) = ∅ := by
      ext x
      constructor
      · intro h
        have hx : x < -1 := h.2
        have hpdf : pdf24 x = 0 := by
          unfold pdf24
          rw [if_neg]
          intro hc
          linarith [hc.1]
        simp [hpdf] at h
      · intro h
        exact absurd h (Set.notMem_empty x)
    rw [hset, measure_empty]
  · unfold pdf24
    exact Measurable.ennreal_ofReal
      (Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const)

theorem p2_4 : p2_4_stmt := by
  intro Ω _ P _ X hX
  dsimp only [prob]
  rw [hX.measureReal_eq (p := fun x : ℝ => -1 ≤ x) measurableSet_Ici]
  change law24.real (Set.Ici (-1 : ℝ)) = 1
  haveI : IsProbabilityMeasure law24 := hX.isProbabilityMeasure_iff.mp inferInstance
  have hzero_real : law24.real (Set.Iio (-1 : ℝ)) = 0 := by
    rw [measureReal_def, law24_Iio_zero, ENNReal.toReal_zero]
  have hcomp : law24.real (Set.Ici (-1 : ℝ))ᶜ = 1 - law24.real (Set.Ici (-1 : ℝ)) :=
    probReal_compl_eq_one_sub measurableSet_Ici
  rw [show (Set.Ici (-1 : ℝ))ᶜ = Set.Iio (-1) from Set.compl_Ici, hzero_real] at hcomp
  linarith

end

end awesome_exams.ma212.final.y2022_spring.p2_4
