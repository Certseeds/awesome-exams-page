module

public import awesome_exams.ma117.midterm.y2019_fall.p5.statement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p5

@[expose] public section

open MeasureTheory

theorem p5_1 : p5_1_stmt := by
  intro a ha
  have hc : Continuous (fun t : ℝ => |a - t| * t ^ 2) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-1 : ℝ) a) (hc.intervalIntegrable (μ := volume) (a : ℝ) 1)
  rw [← hsplit]
  have h1 : (∫ t in (-1 : ℝ)..a, |a - t| * t ^ 2) =
      ∫ t in (-1 : ℝ)..a, (a - t) * t ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt ha.1)] at ht
    change |a - t| * t ^ 2 = (a - t) * t ^ 2
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have h2 : (∫ t in a..(1 : ℝ), |a - t| * t ^ 2) =
      ∫ t in a..(1 : ℝ), (t - a) * t ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt ha.2)] at ht
    change |a - t| * t ^ 2 = (t - a) * t ^ 2
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
    ring
  rw [h1, h2]
  have hG1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => a * t ^ 3 / 3 - t ^ 4 / 4)
      ((a - x) * x ^ 2) x := by
    intro x
    have hp3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    have hp4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
    have hd := ((hp3.const_mul a).div_const 3).sub (hp4.div_const 4)
    convert hd using 1
    ring
  have hG2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ 4 / 4 - a * t ^ 3 / 3)
      ((x - a) * x ^ 2) x := by
    intro x
    have hp3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    have hp4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
    have hd := (hp4.div_const 4).sub ((hp3.const_mul a).div_const 3)
    convert hd using 1
    ring
  have hint1 : IntervalIntegrable (fun t : ℝ => (a - t) * t ^ 2) volume (-1 : ℝ) a :=
    (by fun_prop : Continuous fun t : ℝ => (a - t) * t ^ 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t : ℝ => (t - a) * t ^ 2) volume (a : ℝ) 1 :=
    (by fun_prop : Continuous fun t : ℝ => (t - a) * t ^ 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hG1 x) hint1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hG2 x) hint2]
  ring

theorem p5_2 : p5_2_stmt := by
  have hg_cont : Continuous (fun x : ℝ => 2 * Real.cos x * Real.sqrt (1 + Real.cos x)) := by
    fun_prop
  have hfg : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
      Real.sin (2 * x) / Real.sqrt (1 - Real.cos x) =
        2 * Real.cos x * Real.sqrt (1 + Real.cos x) := by
    intro x hx
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have hwpos : 0 < 1 - Real.cos x := by
      have hcos : Real.cos x < 1 := by
        nlinarith [Real.cos_sq_add_sin_sq x, hx.1, hx.2, hsin]
      linarith
    have hw1pos : 0 < 1 + Real.cos x := by
      have hcos : -1 < Real.cos x := by
        nlinarith [Real.cos_sq_add_sin_sq x, hx.1, hx.2, hsin]
      linarith
    have hr0 : Real.sqrt (1 - Real.cos x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hwpos)
    have hsin_eq : Real.sin x = Real.sqrt (1 - Real.cos x) * Real.sqrt (1 + Real.cos x) := by
      rw [← Real.sqrt_mul (le_of_lt hwpos)]
      have hsq : (1 - Real.cos x) * (1 + Real.cos x) = Real.sin x ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq x]
      rw [hsq, Real.sqrt_sq hsin.le]
    rw [Real.sin_two_mul, hsin_eq]
    field_simp [hr0]
  set F : ℝ → ℝ := fun x =>
    4 * Real.sqrt (1 - Real.cos x) -
      (4 / 3) * ((1 - Real.cos x) * Real.sqrt (1 - Real.cos x)) with hFdef
  have hFcont : Continuous F := by
    rw [hFdef]
    exact (continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop))).sub
      (continuous_const.mul ((by fun_prop : Continuous fun x : ℝ => 1 - Real.cos x).mul
        (Real.continuous_sqrt.comp (by fun_prop))))
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt F (2 * Real.cos x * Real.sqrt (1 + Real.cos x)) x := by
    intro x hx
    have hwpos : 0 < 1 - Real.cos x := by
      have hcos : Real.cos x < 1 := by
        nlinarith [Real.cos_sq_add_sin_sq x, hx.1, hx.2, Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2]
      linarith
    have hwne : 1 - Real.cos x ≠ 0 := ne_of_gt hwpos
    have hw : HasDerivAt (fun y : ℝ => 1 - Real.cos y) (Real.sin x) x := by
      simpa using (Real.hasDerivAt_cos x).const_sub 1
    have hsqrt := hw.sqrt hwne
    have hp1 := hsqrt.const_mul 4
    have hp2 := (hw.mul hsqrt).const_mul (4 / 3)
    have hd := hp1.sub hp2
    rw [← hfg x hx]
    have hd' : HasDerivAt F
        (4 * (Real.sin x / (2 * Real.sqrt (1 - Real.cos x))) -
          (4 / 3) * (Real.sin x * Real.sqrt (1 - Real.cos x) +
            (1 - Real.cos x) * (Real.sin x / (2 * Real.sqrt (1 - Real.cos x))))) x := by
      rw [hFdef]
      exact hd
    convert hd' using 1
    rw [Real.sin_two_mul]
    set r : ℝ := Real.sqrt (1 - Real.cos x) with hrdef
    have hr2 : r ^ 2 = 1 - Real.cos x := Real.sq_sqrt (le_of_lt hwpos)
    have hrne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hwpos)
    have hcosx : Real.cos x = 1 - r ^ 2 := by linarith [hr2]
    rw [hcosx]
    field_simp [hrne]
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ => 2 * Real.cos x * Real.sqrt (1 + Real.cos x)) volume (0 : ℝ) Real.pi :=
    hg_cont.intervalIntegrable _ _
  have hInt_g := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (le_of_lt Real.pi_pos) hFcont.continuousOn hderiv hint
  have hInt_eq : (∫ x in (0 : ℝ)..Real.pi, Real.sin (2 * x) / Real.sqrt (1 - Real.cos x)) =
      ∫ x in (0 : ℝ)..Real.pi, 2 * Real.cos x * Real.sqrt (1 + Real.cos x) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Set.uIoc_of_le (le_of_lt Real.pi_pos)] at hx
    by_cases hxp : x = Real.pi
    · subst hxp
      rw [Real.sin_two_mul, Real.sin_pi, Real.cos_pi]
      norm_num
    · exact hfg x ⟨hx.1, lt_of_le_of_ne hx.2 hxp⟩
  change (∫ x in (0 : ℝ)..Real.pi, Real.sin (2 * x) / Real.sqrt (1 - Real.cos x)) =
    4 * Real.sqrt 2 / 3
  rw [hInt_eq, hInt_g]
  rw [hFdef]
  simp only [Real.cos_pi, Real.cos_zero, sub_neg_eq_add, one_add_one_eq_two, sub_self,
    Real.sqrt_zero]
  norm_num
  ring

end

end awesome_exams.ma117.midterm.y2019_fall.p5
