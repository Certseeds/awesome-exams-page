module

public import awesome_exams.ma117.midterm.y2025_fall.p2_1.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2025_fall.p2_1

open MeasureTheory

public section

private lemma hasDerivAt_two_sub_sqrt (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => 2 * u - 2 * Real.sqrt u) (2 - 1 / Real.sqrt t) t := by
  have hlin : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have hsqrt : HasDerivAt (fun u : ℝ => Real.sqrt u) (1 / (2 * Real.sqrt t)) t :=
    Real.hasDerivAt_sqrt (ne_of_gt ht)
  have h2 : HasDerivAt (fun u : ℝ => 2 * Real.sqrt u) (2 * (1 / (2 * Real.sqrt t))) t :=
    hsqrt.const_mul 2
  convert hlin.sub h2 using 1
  have hsq : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  field_simp [hsq]

private lemma continuousOn_two_sub_inv_sqrt {s : Set ℝ} (hs : ∀ t ∈ s, 0 < t) :
    ContinuousOn (fun t : ℝ => 2 - 1 / Real.sqrt t) s := by
  apply ContinuousOn.sub continuousOn_const
  apply ContinuousOn.div continuousOn_const Real.continuous_sqrt.continuousOn
  intro t ht
  exact ne_of_gt (Real.sqrt_pos.mpr (hs t ht))

theorem p2_1 : p2_1_stmt := by
  have hformula : ∀ x : ℝ, 0 < x → f21 x = 2 * x - 2 * Real.sqrt x := by
    intro x hx
    have hmempos : ∀ t ∈ Set.uIcc (1 : ℝ) x, 0 < t := by
      intro t ht
      rcases le_total (1 : ℝ) x with h1x | hx1
      · rw [Set.uIcc_of_le h1x] at ht
        exact lt_of_lt_of_le zero_lt_one ht.1
      · rw [Set.uIcc_of_ge hx1] at ht
        exact lt_of_lt_of_le hx ht.1
    have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) x,
        HasDerivAt (fun u : ℝ => 2 * u - 2 * Real.sqrt u) (2 - 1 / Real.sqrt t) t :=
      fun t ht => hasDerivAt_two_sub_sqrt t (hmempos t ht)
    have hint : IntervalIntegrable (fun t : ℝ => 2 - 1 / Real.sqrt t) volume 1 x :=
      (continuousOn_two_sub_inv_sqrt hmempos).intervalIntegrable
    have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    unfold f21
    rw [hFT]
    simp [Real.sqrt_one]
  intro x hx y hy hxy
  rw [hformula x hx.1, hformula y hy.1]
  have hsx_lt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx.1.le hxy
  have hsy_lt : Real.sqrt y < 1 / 2 := by
    have hy2 : y < ((1 : ℝ) / 2) ^ 2 := by
      have h : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
      rw [h]
      exact hy.2
    have h := Real.sqrt_lt_sqrt hy.1.le hy2
    simpa [Real.sqrt_sq] using h
  have hdiff : (2 * x - 2 * Real.sqrt x) - (2 * y - 2 * Real.sqrt y)
      = 2 * (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y - 1) := by
    nlinarith [Real.sq_sqrt hx.1.le, Real.sq_sqrt hy.1.le]
  have h1 : Real.sqrt x - Real.sqrt y < 0 := by linarith
  have h2 : Real.sqrt x + Real.sqrt y - 1 < 0 := by linarith
  have hprod : 0 < 2 * (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y - 1) := by
    have := mul_pos_of_neg_of_neg h1 h2
    linarith
  linarith [hdiff, hprod]

end

end awesome_exams.ma117.midterm.y2025_fall.p2_1
