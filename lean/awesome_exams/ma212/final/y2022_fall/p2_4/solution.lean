module

public import awesome_exams.ma212.final.y2022_fall.p2_4.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p2_4

open MeasureTheory

public section

private lemma law24_univ (a b : ℝ) :
    law24 a b Set.univ =
      ENNReal.ofReal (1 / 2) + ENNReal.ofReal a + ENNReal.ofReal b := by
  simp [law24, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply]

private lemma integral_law24 (a b : ℝ) (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂law24 a b =
      (ENNReal.ofReal (1 / 2)).toReal * f (-2) +
        (ENNReal.ofReal a).toReal * f 1 +
        (ENNReal.ofReal b).toReal * f 3 := by
  have h1 : Integrable f (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-2 : ℝ)) :=
    (integrable_dirac (a := (-2 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal a • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable f (ENNReal.ofReal b • Measure.dirac (3 : ℝ)) :=
    (integrable_dirac (a := (3 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h12 : Integrable f
      (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-2 : ℝ) +
        ENNReal.ofReal a • Measure.dirac (1 : ℝ)) :=
    h1.add_measure h2
  rw [law24, MeasureTheory.integral_add_measure h12 h3,
    MeasureTheory.integral_add_measure h1 h2,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac,
    MeasureTheory.integral_dirac]
  simp [smul_eq_mul]

theorem p2_4 : p2_4_stmt := by
  intro a b ha hb hlaw hint0
  have htot : ENNReal.ofReal (1 / 2) + ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← law24_univ a b]
    exact hlaw
  have htot_re : (1 / 2 : ℝ) + a + b = 1 := by
    have h := congrArg ENNReal.toReal htot
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp),
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb] at h
    simpa using h
  have hint_id : -1 + a + 3 * b = 0 := by
    have h := integral_law24 a b (fun x : ℝ => x)
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at h
    norm_num at h
    rw [hint0] at h
    nlinarith [h]
  have ha_val : a = 1 / 4 := by linarith
  have hb_val : b = 1 / 4 := by linarith
  have hint_sq : ∫ x : ℝ, x ^ 2 ∂law24 a b = 2 + a + 9 * b := by
    have h := integral_law24 a b (fun x : ℝ => x ^ 2)
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at h
    norm_num at h
    nlinarith [h]
  rw [ProbabilityTheory.variance_of_integral_eq_zero
    (X := fun x : ℝ => x) (μ := law24 a b) measurable_id.aemeasurable hint0]
  rw [hint_sq, ha_val, hb_val]
  norm_num

end

end awesome_exams.ma212.final.y2022_fall.p2_4
