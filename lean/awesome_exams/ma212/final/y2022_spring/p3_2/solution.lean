module

public import awesome_exams.ma212.final.y2022_spring.p3_2.statement
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p3_2

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

public section

private lemma integrable_scaled_dirac (a : ℝ) (c : ℝ≥0∞) (hc : c ≠ ∞) (f : ℝ → ℝ) :
    Integrable f (c • Measure.dirac a) := by
  exact (integrable_dirac (a := a) (f := f) (by simp)).smul_measure hc

private lemma integral_smul_dirac (a : ℝ) (c : ℝ≥0∞) (f : ℝ → ℝ) :
    ∫ x, f x ∂(c • Measure.dirac a) = c.toReal * f a := by
  rw [integral_smul_measure, integral_dirac, smul_eq_mul]

private lemma integral_law32 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (f : ℝ → ℝ) :
    ∫ x, f x ∂law32 a b = b * f a + (1 / 2) * f 1 + a * f b := by
  unfold law32
  have hc1 : ENNReal.ofReal b ≠ ∞ := ENNReal.ofReal_ne_top
  have hc2 : ENNReal.ofReal (1 / 2) ≠ ∞ := ENNReal.ofReal_ne_top
  have hc3 : ENNReal.ofReal a ≠ ∞ := ENNReal.ofReal_ne_top
  have h1 := integrable_scaled_dirac a (ENNReal.ofReal b) hc1 f
  have h2 := integrable_scaled_dirac 1 (ENNReal.ofReal (1 / 2)) hc2 f
  have h3 := integrable_scaled_dirac b (ENNReal.ofReal a) hc3 f
  rw [integral_add_measure (integrable_add_measure.mpr ⟨h1, h2⟩) h3,
    integral_add_measure h1 h2,
    integral_smul_dirac, integral_smul_dirac, integral_smul_dirac]
  rw [ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal ha]

private lemma mean32_eq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mean32 a b = 2 * a * b + 1 / 2 := by
  unfold mean32
  rw [integral_law32 a b ha hb (fun x : ℝ => x)]
  ring

private lemma integral_f_law32 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : a + b + 1 / 2 = 1) :
    ∫ x, (x / 2 - 1 / 4) ∂law32 a b = a * b := by
  rw [integral_law32 a b ha hb (fun x : ℝ => x / 2 - 1 / 4)]
  have hsum' : a + b = 1 / 2 := by linarith
  linarith

private lemma varZ32_eq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : a + b + 1 / 2 = 1) :
    varZ32 a b =
      ∫ x, (x / 2 - 1 / 4 - a * b) ^ 2 ∂law32 a b := by
  unfold varZ32
  have hf : AEMeasurable (fun x : ℝ => x / 2 - 1 / 4) (law32 a b) := by fun_prop
  rw [variance_eq_integral hf]
  have hm : ∫ x, (x / 2 - 1 / 4) ∂law32 a b = a * b :=
    integral_f_law32 a b ha hb hsum
  rw [hm]

theorem p3_2_1 : p3_2_1_stmt := by
  intro a b ha hb hsum hmean
  have hm := mean32_eq a b ha hb
  rw [hm] at hmean
  have hab : a * b = 1 / 18 := by linarith
  have hsum' : a + b = 1 / 2 := by linarith
  nlinarith [hab, hsum']

theorem p3_2_2 : p3_2_2_stmt := by
  intro a b ha hb hsum hmean
  rw [varZ32_eq a b ha hb hsum]
  rw [integral_law32 a b ha hb (fun x : ℝ => (x / 2 - 1 / 4 - a * b) ^ 2)]
  have hab : a * b = 1 / 18 := by
    have hm := mean32_eq a b ha hb
    rw [hm] at hmean
    linarith
  have hsum' : a + b = 1 / 2 := by linarith
  rw [hab]
  nlinarith [hsum', hab]

theorem p3_2 : p3_2_stmt := ⟨p3_2_1, p3_2_2⟩

end

end awesome_exams.ma212.final.y2022_spring.p3_2
