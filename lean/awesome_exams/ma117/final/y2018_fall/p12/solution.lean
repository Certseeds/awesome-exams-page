module

public import awesome_exams.ma117.final.y2018_fall.p12.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p12

open MeasureTheory
open scoped Interval

public section

private lemma y_sq_eq (x : ℝ) : (y x) ^ 2 = 1 / (1 + x ^ 2) := by
  unfold y
  have hdpos : 0 < 1 + x ^ 2 := by positivity
  have hsqrtpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hdpos
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hdpos.le
  field_simp [hsqrtpos.ne']
  rw [hsq]

private lemma hasDerivAt_H (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.pi * Real.arctan t)
      (Real.pi / (1 + x ^ 2)) x := by
  have h0 := (Real.hasDerivAt_arctan x).const_mul Real.pi
  convert h0 using 1
  ring

theorem p12 : p12_stmt := by
  have hy_fun : (fun x : ℝ => Real.pi * (y x) ^ 2) =
      fun x : ℝ => Real.pi / (1 + x ^ 2) := by
    funext x
    rw [y_sq_eq x]
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ => Real.pi / (1 + x ^ 2)) volume a b := by
    have hcont : Continuous fun x : ℝ => Real.pi / (1 + x ^ 2) := by
      have hden : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by intro x; positivity
      fun_prop
    exact hcont.intervalIntegrable a b
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Real.pi * Real.arctan t)
        (Real.pi / (1 + x ^ 2)) x := by
    intro x _
    exact hasDerivAt_H x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have ha_eq : a = -(Real.sqrt 3)⁻¹ := by
    unfold a
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by
      rw [← pow_two, Real.sq_sqrt (by norm_num)]
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]
    linarith
  have ha_val : Real.arctan a = -(Real.pi / 6) := by
    rw [ha_eq, Real.arctan_neg, Real.arctan_inv_sqrt_three]
  have hb_val : Real.arctan b = Real.pi / 3 := by
    unfold b
    exact Real.arctan_sqrt_three
  change ∫ x in a..b, Real.pi * (y x) ^ 2 = Real.pi ^ 2 / 2
  rw [hy_fun]
  calc ∫ x in a..b, Real.pi / (1 + x ^ 2)
      = (Real.pi * Real.arctan b) - (Real.pi * Real.arctan a) := hFTC
    _ = Real.pi ^ 2 / 2 := by
      rw [ha_val, hb_val]
      field_simp
      ring

end

end awesome_exams.ma117.final.y2018_fall.p12
