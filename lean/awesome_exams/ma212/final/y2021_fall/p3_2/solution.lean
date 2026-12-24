module

public import awesome_exams.ma212.final.y2021_fall.p3_2.statement
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2021_fall.p3_2

open MeasureTheory ProbabilityTheory

public section

private lemma integrable_smul_dirac_real (c x0 : ℝ) (f : ℝ → ℝ) :
    Integrable f (ENNReal.ofReal c • Measure.dirac x0) := by
  by_cases hc : c ≤ 0
  · have hzero : ENNReal.ofReal c = 0 := ENNReal.ofReal_eq_zero.mpr hc
    rw [hzero, zero_smul]
    exact integrable_zero_measure
  · have hpos : 0 < c := lt_of_not_ge hc
    have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [integrable_smul_measure hc0 hctop]
    exact integrable_dirac (by simp)

private lemma integral_probMeasure32 (a b : ℝ) (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂(probMeasure32 a b) =
      (ENNReal.ofReal a).toReal * f a +
        (ENNReal.ofReal (1 / 4)).toReal * f 1 +
          (ENNReal.ofReal b).toReal * f 4 := by
  unfold probMeasure32
  have h12 : Integrable f (ENNReal.ofReal a • Measure.dirac a +
      ENNReal.ofReal (1 / 4) • Measure.dirac 1) :=
    (integrable_smul_dirac_real a a f).add_measure (integrable_smul_dirac_real (1 / 4) 1 f)
  have h3 : Integrable f (ENNReal.ofReal b • Measure.dirac 4) :=
    integrable_smul_dirac_real b 4 f
  rw [integral_add_measure h12 h3, integral_add_measure
    (integrable_smul_dirac_real a a f) (integrable_smul_dirac_real (1 / 4) 1 f)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]

private lemma integral_probMeasure32_of_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂(probMeasure32 a b) =
      a * f a + (1 / 4 : ℝ) * f 1 + b * f 4 := by
  rw [integral_probMeasure32 a b f]
  simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

theorem p3_2_1 : p3_2_1_stmt := by
  intro a b ha hb hsum hmean
  rw [integral_probMeasure32_of_nonneg a b ha hb (fun x => x)] at hmean
  have hb_eq : b = (3 : ℝ) / 4 - a := by linarith
  have hquad : a ^ 2 - 4 * a + (7 : ℝ) / 4 = 0 := by
    rw [hb_eq] at hmean
    norm_num at hmean
    nlinarith
  have hbound : a ≤ (3 : ℝ) / 4 := by linarith
  have hfac : (a - (1 : ℝ) / 2) * (a - (7 : ℝ) / 2) = 0 := by
    have h : (a - (1 : ℝ) / 2) * (a - (7 : ℝ) / 2) =
        a ^ 2 - 4 * a + (7 : ℝ) / 4 := by ring
    rw [h, hquad]
  have ha1 : a = (1 : ℝ) / 2 := by
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  have hb1 : b = (1 : ℝ) / 4 := by rw [hb_eq, ha1]; norm_num
  exact ⟨ha1, hb1⟩

theorem p3_2_2 : p3_2_2_stmt := by
  intro a b ha hb hsum hmean
  obtain ⟨ha1, hb1⟩ := p3_2_1 a b ha hb hsum hmean
  subst ha1
  subst hb1
  have hf_ae : AEMeasurable (fun x : ℝ => 2 * x + 1)
      (probMeasure32 (1 / 2) (1 / 4)) :=
    (by fun_prop : Measurable (fun x : ℝ => 2 * x + 1)).aemeasurable
  rw [variance_eq_integral hf_ae]
  rw [integral_probMeasure32_of_nonneg (1 / 2) (1 / 4) (by norm_num) (by norm_num)
    (fun x : ℝ => 2 * x + 1)]
  norm_num
  rw [integral_probMeasure32_of_nonneg (1 / 2) (1 / 4) (by norm_num) (by norm_num)
    (fun x : ℝ => (2 * x + 1 - 4) ^ 2)]
  norm_num

theorem p3_2 : p3_2_stmt := ⟨p3_2_1, p3_2_2⟩

end

end awesome_exams.ma212.final.y2021_fall.p3_2
