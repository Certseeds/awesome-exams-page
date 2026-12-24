module

public import awesome_exams.ma212.final.y2023_spring.p1_2.statement
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2023_spring.p1_2

open MeasureTheory

public section

private lemma pdf12_nonneg (lam x : ℝ) : 0 ≤ pdf12 lam x := by
  unfold pdf12
  split_ifs <;> positivity

private lemma pdf12_measurable (lam : ℝ) : Measurable (pdf12 lam) := by
  have heq : pdf12 lam = (Set.Ioi (0 : ℝ)).indicator
      (fun x : ℝ => lam ^ 2 * x * Real.exp (-(lam * x))) := by
    ext x
    unfold pdf12
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx, ite_eq_left hx]
    · rw [Set.indicator_of_notMem hx, ite_eq_right hx]
  rw [heq]
  exact (by fun_prop : Measurable fun x : ℝ => lam ^ 2 * x * Real.exp (-(lam * x))).indicator
    measurableSet_Ioi

private lemma real_withDensity (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfm : Measurable f) {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).real s = ∫ x in s, f x := by
  rw [measureReal_def, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict s)
    (by filter_upwards with x; exact hf x) (hfm.aestronglyMeasurable.restrict)).symm

private lemma integral_withDensity_ofReal_eq (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfm : Measurable f) (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂(volume.withDensity (fun x => ENNReal.ofReal (f x))) =
      ∫ x : ℝ, f x * g x := by
  rw [integral_withDensity_eq_integral_toReal_smul]
  · have htoReal : ∀ x : ℝ, (ENNReal.ofReal (f x)).toReal = f x :=
      fun x => ENNReal.toReal_ofReal (hf x)
    simp_rw [htoReal, smul_eq_mul]
  · exact Measurable.ennreal_ofReal hfm
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

private lemma integral_pdf12 (lam : ℝ) (hlam : 0 < lam) :
    ∫ x : ℝ, pdf12 lam x = 1 := by
  have heq : pdf12 lam = (Set.Ioi (0 : ℝ)).indicator
      (fun x : ℝ => lam ^ 2 * x * Real.exp (-(lam * x))) := by
    ext x
    unfold pdf12
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx, ite_eq_left hx]
    · rw [Set.indicator_of_notMem hx, ite_eq_right hx]
  rw [heq, integral_indicator measurableSet_Ioi]
  have hrewrite : Set.EqOn (fun x : ℝ => lam ^ 2 * x * Real.exp (-(lam * x)))
      (fun x : ℝ => lam ^ 2 * (x ^ ((2 : ℝ) - 1) * Real.exp (-(lam * x)))) (Set.Ioi 0) := by
    intro x hx
    have hxpos : 0 < x := hx
    dsimp only
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrewrite]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) hlam]
  have hgamma : Real.Gamma (2 : ℝ) = 1 := by norm_num
  rw [hgamma, mul_one, Real.rpow_two]
  rw [one_div, inv_pow]
  exact mul_inv_cancel₀ (pow_ne_zero 2 hlam.ne')

private lemma integral_pdf12_inv (lam : ℝ) (hlam : 0 < lam) :
    ∫ x : ℝ, pdf12 lam x * x⁻¹ = lam := by
  have hfun : (fun x : ℝ => pdf12 lam x * x⁻¹) =
      (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => lam ^ 2 * Real.exp (-(lam * x))) := by
    ext x
    unfold pdf12
    by_cases hx : 0 < x
    · have hxne : x ≠ 0 := hx.ne'
      rw [ite_eq_left hx, Set.indicator_of_mem hx]
      field_simp [hxne]
    · rw [ite_eq_right hx, Set.indicator_of_notMem hx, zero_mul]
  rw [hfun, integral_indicator measurableSet_Ioi]
  have hrewrite : Set.EqOn (fun x : ℝ => lam ^ 2 * Real.exp (-(lam * x)))
      (fun x : ℝ => lam ^ 2 * (x ^ ((1 : ℝ) - 1) * Real.exp (-(lam * x)))) (Set.Ioi 0) := by
    intro x hx
    have hxpos : 0 < x := hx
    dsimp only
    rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hrewrite]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hlam]
  rw [Real.Gamma_one, mul_one, Real.rpow_one]
  field_simp [hlam.ne']

theorem p1_2 : p1_2_stmt := by
  intro lam hlam
  constructor
  · rw [isProbabilityMeasure_iff_real]
    change (volume.withDensity (fun x : ℝ => ENNReal.ofReal (pdf12 lam x))).real Set.univ = 1
    rw [real_withDensity (pdf12 lam) (pdf12_nonneg lam) (pdf12_measurable lam) MeasurableSet.univ,
      setIntegral_univ, integral_pdf12 lam hlam]
  · change ∫ x : ℝ, x⁻¹ ∂(volume.withDensity (fun x : ℝ => ENNReal.ofReal (pdf12 lam x))) = lam
    rw [integral_withDensity_ofReal_eq (pdf12 lam) (pdf12_nonneg lam) (pdf12_measurable lam)
      (fun x : ℝ => x⁻¹)]
    exact integral_pdf12_inv lam hlam

end

end awesome_exams.ma212.final.y2023_spring.p1_2
