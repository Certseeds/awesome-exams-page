module

public import awesome_exams.ma212.final.y2022_spring.p3_5.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p3_5

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

private lemma integrable_scaled_dirac (a : ℝ) (c : ℝ≥0∞) (hc : c ≠ ∞) (f : ℝ → ℝ) :
    Integrable f (c • Measure.dirac a) := by
  exact (integrable_dirac (a := a) (f := f) (by simp)).smul_measure hc

private lemma integral_smul_dirac (a : ℝ) (c : ℝ≥0∞) (f : ℝ → ℝ) :
    ∫ x, f x ∂(c • Measure.dirac a) = c.toReal * f a := by
  rw [integral_smul_measure, integral_dirac, smul_eq_mul]

private lemma integral_law35 (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂law35 θ =
      θ ^ 2 * f 1 + 2 * θ * (1 - θ) * f 2 + (1 - θ) ^ 2 * f 3 := by
  unfold law35
  have hp1 : pmf35 θ 1 = θ ^ 2 := by simp [pmf35]
  have hp2 : pmf35 θ 2 = 2 * θ * (1 - θ) := by simp [pmf35]
  have hp3 : pmf35 θ 3 = (1 - θ) ^ 2 := by simp [pmf35]
  have hc1 : ENNReal.ofReal (pmf35 θ 1) ≠ ∞ := ENNReal.ofReal_ne_top
  have hc2 : ENNReal.ofReal (pmf35 θ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  have hc3 : ENNReal.ofReal (pmf35 θ 3) ≠ ∞ := ENNReal.ofReal_ne_top
  have h1i := integrable_scaled_dirac 1 (ENNReal.ofReal (pmf35 θ 1)) hc1 f
  have h2i := integrable_scaled_dirac 2 (ENNReal.ofReal (pmf35 θ 2)) hc2 f
  have h3i := integrable_scaled_dirac 3 (ENNReal.ofReal (pmf35 θ 3)) hc3 f
  rw [integral_add_measure (integrable_add_measure.mpr ⟨h1i, h2i⟩) h3i,
    integral_add_measure h1i h2i,
    integral_smul_dirac, integral_smul_dirac, integral_smul_dirac]
  rw [hp1, hp2, hp3,
    ENNReal.toReal_ofReal (sq_nonneg θ),
    ENNReal.toReal_ofReal (by nlinarith),
    ENNReal.toReal_ofReal (sq_nonneg (1 - θ))]

private lemma mean35_eq (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    mean35 θ = 3 - 2 * θ := by
  unfold mean35
  rw [integral_law35 θ h0 h1 (fun x : ℝ => x)]
  ring

private lemma likelihood35_eq (θ : ℝ) :
    likelihood35 θ = 2 * θ ^ 5 * (1 - θ) := by
  unfold likelihood35 pmf35
  simp
  ring

private lemma likelihood_max (θ : ℝ) (h0 : 0 < θ) (_h1 : θ < 1) :
    likelihood35 θ ≤ likelihood35 (5 / 6) ∧
      (likelihood35 θ = likelihood35 (5 / 6) → θ = 5 / 6) := by
  let y : ℝ := 6 * θ
  let R : ℝ := y ^ 4 + 4 * y ^ 3 + 15 * y ^ 2 + 50 * y + 125
  have hy : 0 < y := by positivity
  have hRpos : 0 < R := by positivity
  have hd : likelihood35 (5 / 6) - likelihood35 θ
      = (2 / 6 ^ 6 : ℝ) * ((y - 5) ^ 2 * R) := by
    rw [likelihood35_eq, likelihood35_eq]
    simp only [y, R]
    ring
  have hnonneg : 0 ≤ (2 / 6 ^ 6 : ℝ) * ((y - 5) ^ 2 * R) := by positivity
  constructor
  · linarith
  · intro heq
    have hdiff0 : likelihood35 (5 / 6) - likelihood35 θ = 0 := by linarith
    rw [hd] at hdiff0
    have hcoef : (2 / 6 ^ 6 : ℝ) ≠ 0 := by norm_num
    have hprod : (y - 5) ^ 2 * R = 0 := by
      rcases mul_eq_zero.mp hdiff0 with h | h
      · exact absurd h hcoef
      · exact h
    have hsq0 : (y - 5) ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hRpos)
    have hy5 : y - 5 = 0 := pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hsq0
    have : y = 5 := by linarith
    simp only [y] at this
    linarith

theorem p3_5_1 : p3_5_1_stmt := by
  intro θ h0 h1
  exact likelihood_max θ h0 h1

theorem p3_5_2 : p3_5_2_stmt := by
  intro θ h0 h1
  have hm := mean35_eq θ h0 h1
  refine ⟨hm, ?_⟩
  rw [hm]
  constructor <;> intro h <;> linarith

theorem p3_5 : p3_5_stmt := ⟨p3_5_1, p3_5_2⟩


end

end awesome_exams.ma212.final.y2022_spring.p3_5
