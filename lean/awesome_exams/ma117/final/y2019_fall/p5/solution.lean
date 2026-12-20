module

public import awesome_exams.ma117.final.y2019_fall.p5.statement
import Mathlib.Tactic.Lemma
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p5

open MeasureTheory
open scoped Interval

public section

private noncomputable abbrev G5 (x : ℝ) : ℝ := upperCurve x - lowerCurve x

private lemma hasDerivAt_outerPoly (x : ℝ) :
    HasDerivAt (fun y : ℝ => -y ^ 3 / 6 + 8 * y) (-x ^ 2 / 2 + 8) x := by
  have hpow := (hasDerivAt_pow 3 x).const_mul (-(1 / 6 : ℝ))
  have hid := (hasDerivAt_id x).const_mul (8 : ℝ)
  have h := hpow.add hid
  convert h using 1
  · ext y
    simp only [Pi.add_apply, id_eq]
    ring
  · norm_num
    ring

private lemma hasDerivAt_innerPoly (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 3 / 2) (3 * x ^ 2 / 2) x := by
  have h := (hasDerivAt_pow 3 x).div_const 2
  convert h using 1

theorem p5 : p5_stmt := by
  constructor
  · intro x
    simp only [lowerCurve, upperCurve, abs_le, Set.mem_Icc]
    constructor
    · rintro ⟨_, h2⟩
      have hx2 : x ^ 2 ≤ 16 := by linarith
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      have hx2 : x ^ 2 ≤ 16 := by nlinarith
      constructor <;> nlinarith [sq_nonneg x]
  · have hcont : Continuous G5 := by
      change Continuous (fun x : ℝ => upperCurve x - lowerCurve x)
      unfold upperCurve lowerCurve
      fun_prop
    have hint_12 : IntervalIntegrable G5 volume (-4 : ℝ) (-2 : ℝ) :=
      hcont.intervalIntegrable _ _
    have hint_23 : IntervalIntegrable G5 volume (-2 : ℝ) 2 :=
      hcont.intervalIntegrable _ _
    have hint_34 : IntervalIntegrable G5 volume (2 : ℝ) 4 :=
      hcont.intervalIntegrable _ _
    have hsplit1 : (∫ x in (-4 : ℝ)..(-2 : ℝ), G5 x) + (∫ x in (-2 : ℝ)..(2 : ℝ), G5 x) =
        ∫ x in (-4 : ℝ)..(2 : ℝ), G5 x :=
      intervalIntegral.integral_add_adjacent_intervals hint_12 hint_23
    have hsplit2 : (∫ x in (-4 : ℝ)..(2 : ℝ), G5 x) + (∫ x in (2 : ℝ)..(4 : ℝ), G5 x) =
        ∫ x in (-4 : ℝ)..(4 : ℝ), G5 x :=
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-4) 2) hint_34
    have hcongr1 : Set.EqOn G5 (fun x : ℝ => -x ^ 2 / 2 + 8)
        (Set.Ioo (-4 : ℝ) (-2 : ℝ)) := by
      intro x hx
      have h1 : x - 2 < 0 := by linarith [hx.2]
      have h2 : x + 2 < 0 := by linarith [hx.2]
      have hprod : 0 < (x - 2) * (x + 2) := mul_pos_of_neg_of_neg h1 h2
      have hx2 : 4 < x ^ 2 := by
        have hpq : (x - 2) * (x + 2) = x ^ 2 - 4 := by ring
        linarith
      have habs : |x ^ 2 - 4| = x ^ 2 - 4 :=
        abs_of_pos (show 0 < x ^ 2 - 4 by linarith [hx2])
      simp [G5, upperCurve, lowerCurve, habs]
      ring
    have hcongr2 : Set.EqOn G5 (fun x : ℝ => 3 * x ^ 2 / 2)
        (Set.Ioo (-2 : ℝ) 2) := by
      intro x hx
      have h1 : x - 2 < 0 := by linarith [hx.2]
      have h2 : 0 < x + 2 := by linarith [hx.1]
      have hprod : (x - 2) * (x + 2) < 0 := mul_neg_of_neg_of_pos h1 h2
      have hx2 : x ^ 2 < 4 := by
        have hpq : (x - 2) * (x + 2) = x ^ 2 - 4 := by ring
        linarith
      have habs : |x ^ 2 - 4| = 4 - x ^ 2 := by
        rw [abs_of_neg (show x ^ 2 - 4 < 0 by linarith [hx2])]
        ring
      simp [G5, upperCurve, lowerCurve, habs]
      ring
    have hcongr3 : Set.EqOn G5 (fun x : ℝ => -x ^ 2 / 2 + 8)
        (Set.Ioo (2 : ℝ) 4) := by
      intro x hx
      have h1 : 0 < x - 2 := by linarith [hx.1]
      have h2 : 0 < x + 2 := by linarith [hx.1]
      have hprod : 0 < (x - 2) * (x + 2) := mul_pos h1 h2
      have hx2 : 4 < x ^ 2 := by
        have hpq : (x - 2) * (x + 2) = x ^ 2 - 4 := by ring
        linarith
      have habs : |x ^ 2 - 4| = x ^ 2 - 4 :=
        abs_of_pos (show 0 < x ^ 2 - 4 by linarith [hx2])
      simp [G5, upperCurve, lowerCurve, habs]
      ring
    have hpolyCont1 : Continuous (fun x : ℝ => -x ^ 2 / 2 + 8) := by fun_prop
    have hpolyCont2 : Continuous (fun x : ℝ => 3 * x ^ 2 / 2) := by fun_prop
    have hI1 : (∫ x in (-4 : ℝ)..(-2 : ℝ), G5 x) = 20 / 3 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-4 : ℝ) ≤ -2) hcongr1]
      have hint : IntervalIntegrable (fun x : ℝ => -x ^ 2 / 2 + 8) volume (-4) (-2) :=
        hpolyCont1.intervalIntegrable _ _
      have hderiv : ∀ x ∈ Set.uIcc (-4 : ℝ) (-2 : ℝ),
          HasDerivAt (fun y : ℝ => -y ^ 3 / 6 + 8 * y) (-x ^ 2 / 2 + 8) x := by
        intro x _
        exact hasDerivAt_outerPoly x
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [hftc]
      norm_num
    have hI2 : (∫ x in (-2 : ℝ)..(2 : ℝ), G5 x) = 8 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-2 : ℝ) ≤ 2) hcongr2]
      have hint : IntervalIntegrable (fun x : ℝ => 3 * x ^ 2 / 2) volume (-2) 2 :=
        hpolyCont2.intervalIntegrable _ _
      have hderiv : ∀ x ∈ Set.uIcc (-2 : ℝ) 2,
          HasDerivAt (fun y : ℝ => y ^ 3 / 2) (3 * x ^ 2 / 2) x := by
        intro x _
        exact hasDerivAt_innerPoly x
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [hftc]
      norm_num
    have hI3 : (∫ x in (2 : ℝ)..(4 : ℝ), G5 x) = 20 / 3 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (2 : ℝ) ≤ 4) hcongr3]
      have hint : IntervalIntegrable (fun x : ℝ => -x ^ 2 / 2 + 8) volume 2 4 :=
        hpolyCont1.intervalIntegrable _ _
      have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) 4,
          HasDerivAt (fun y : ℝ => -y ^ 3 / 6 + 8 * y) (-x ^ 2 / 2 + 8) x := by
        intro x _
        exact hasDerivAt_outerPoly x
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [hftc]
      norm_num
    have htotal : (∫ x in (-4 : ℝ)..(4 : ℝ), G5 x) =
        (∫ x in (-4 : ℝ)..(-2 : ℝ), G5 x) + (∫ x in (-2 : ℝ)..(2 : ℝ), G5 x) +
          (∫ x in (2 : ℝ)..(4 : ℝ), G5 x) := by
      linarith [hsplit1, hsplit2]
    change (∫ x in (-4 : ℝ)..(4 : ℝ), upperCurve x - lowerCurve x) = 64 / 3
    rw [htotal, hI1, hI2, hI3]
    norm_num

end

end awesome_exams.ma117.final.y2019_fall.p5
