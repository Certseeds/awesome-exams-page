module

public import awesome_exams.ma127.midterm.y2018_spring_2.p5.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p5

open MeasureTheory
open scoped Interval

@[expose] public section

private lemma integrand5_eq (t : ℝ) :
    Real.sqrt ((-3 * Real.cos t ^ 2 * Real.sin t) ^ 2 +
      (3 * Real.sin t ^ 2 * Real.cos t) ^ 2) =
      (3 / 2 : ℝ) * |Real.sin (2 * t)| := by
  have hinside : (-3 * Real.cos t ^ 2 * Real.sin t) ^ 2 +
      (3 * Real.sin t ^ 2 * Real.cos t) ^ 2 =
        (3 * Real.cos t * Real.sin t) ^ 2 := by
    linear_combination
      (9 * Real.cos t ^ 2 * Real.sin t ^ 2) * (Real.sin_sq_add_cos_sq t)
  rw [hinside, Real.sqrt_sq_eq_abs, Real.sin_two_mul]
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  ring

private lemma sin_two_mul_nonneg_Icc0 (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ Real.sin (2 * t) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith [Real.pi_pos, ht.1, ht.2]

private lemma sin_two_mul_nonpos_Icc1 (t : ℝ)
    (ht : t ∈ Set.Icc (Real.pi / 2) Real.pi) : Real.sin (2 * t) ≤ 0 := by
  have hu : 0 ≤ 2 * t - Real.pi ∧ 2 * t - Real.pi ≤ Real.pi :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsin : Real.sin (2 * t) = -Real.sin (2 * t - Real.pi) := by
    simp
  rw [hsin]
  exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)

private lemma sin_two_mul_nonneg_Icc2 (t : ℝ)
    (ht : t ∈ Set.Icc Real.pi (3 * Real.pi / 2)) : 0 ≤ Real.sin (2 * t) := by
  have hu : 0 ≤ 2 * t - 2 * Real.pi ∧ 2 * t - 2 * Real.pi ≤ Real.pi :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsin : Real.sin (2 * t) = Real.sin (2 * t - 2 * Real.pi) := by
    simp
  rw [hsin]
  exact Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2

private lemma sin_two_mul_nonpos_Icc3 (t : ℝ)
    (ht : t ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) : Real.sin (2 * t) ≤ 0 := by
  have huv : 0 ≤ 2 * t - 2 * Real.pi - Real.pi ∧
      2 * t - 2 * Real.pi - Real.pi ≤ Real.pi :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsin : Real.sin (2 * t) =
      -Real.sin (2 * t - 2 * Real.pi - Real.pi) := by
    simp
  rw [hsin]
  exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi huv.1 huv.2)

private lemma hasDerivAt_F5_pos (t : ℝ) :
    HasDerivAt (fun s : ℝ => -(3 / 4 : ℝ) * Real.cos (2 * s))
      ((3 / 2 : ℝ) * Real.sin (2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s) (2 : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
    (Real.hasDerivAt_cos (2 * t)).comp t h1
  have h3 := h2.const_mul (-(3 / 4 : ℝ))
  convert h3 using 1
  ring

private lemma hasDerivAt_F5_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ => (3 / 4 : ℝ) * Real.cos (2 * s))
      (-(3 / 2 : ℝ) * Real.sin (2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s) (2 : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
    (Real.hasDerivAt_cos (2 * t)).comp t h1
  have h3 := h2.const_mul (3 / 4 : ℝ)
  convert h3 using 1
  ring

private lemma integral5_0 :
    (∫ t in (0 : ℝ)..(Real.pi / 2), (3 / 2 : ℝ) * |Real.sin (2 * t)|) = 3 / 2 := by
  have hcongr : Set.EqOn (fun t : ℝ => (3 / 2 : ℝ) * |Real.sin (2 * t)|)
      (fun t : ℝ => (3 / 2 : ℝ) * Real.sin (2 * t))
      (Set.uIcc (0 : ℝ) (Real.pi / 2)) := by
    intro t ht
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at ht
    have hsin := sin_two_mul_nonneg_Icc0 t ht
    change (3 / 2 : ℝ) * |Real.sin (2 * t)| =
      (3 / 2 : ℝ) * Real.sin (2 * t)
    rw [abs_of_nonneg hsin]
  rw [intervalIntegral.integral_congr hcongr]
  have hcont : Continuous (fun t : ℝ => (3 / 2 : ℝ) * Real.sin (2 * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => -(3 / 4 : ℝ) * Real.cos (2 * s))
    (f' := fun t : ℝ => (3 / 2 : ℝ) * Real.sin (2 * t))
    (fun t _ => hasDerivAt_F5_pos t)
    (hcont.intervalIntegrable (0 : ℝ) (Real.pi / 2))]
  have hcos1 : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  have hcos0 : Real.cos (2 * 0) = 1 := by norm_num
  rw [hcos1, hcos0]
  norm_num

private lemma integral5_1 :
    (∫ t in (Real.pi / 2)..Real.pi, (3 / 2 : ℝ) * |Real.sin (2 * t)|) = 3 / 2 := by
  have hcongr : Set.EqOn (fun t : ℝ => (3 / 2 : ℝ) * |Real.sin (2 * t)|)
      (fun t : ℝ => -(3 / 2 : ℝ) * Real.sin (2 * t))
      (Set.uIcc (Real.pi / 2) Real.pi) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at ht
    have hsin := sin_two_mul_nonpos_Icc1 t ht
    change (3 / 2 : ℝ) * |Real.sin (2 * t)| =
      -(3 / 2 : ℝ) * Real.sin (2 * t)
    rw [abs_of_nonpos hsin]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hcont : Continuous (fun t : ℝ => -(3 / 2 : ℝ) * Real.sin (2 * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => (3 / 4 : ℝ) * Real.cos (2 * s))
    (f' := fun t : ℝ => -(3 / 2 : ℝ) * Real.sin (2 * t))
    (fun t _ => hasDerivAt_F5_neg t)
    (hcont.intervalIntegrable (Real.pi / 2) Real.pi)]
  have hcos2pi : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
  have hcospi : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  rw [hcos2pi, hcospi]
  norm_num

private lemma integral5_2 :
    (∫ t in Real.pi..(3 * Real.pi / 2), (3 / 2 : ℝ) * |Real.sin (2 * t)|) = 3 / 2 := by
  have hcongr : Set.EqOn (fun t : ℝ => (3 / 2 : ℝ) * |Real.sin (2 * t)|)
      (fun t : ℝ => (3 / 2 : ℝ) * Real.sin (2 * t))
      (Set.uIcc Real.pi (3 * Real.pi / 2)) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi ≤ 3 * Real.pi / 2)] at ht
    have hsin := sin_two_mul_nonneg_Icc2 t ht
    change (3 / 2 : ℝ) * |Real.sin (2 * t)| =
      (3 / 2 : ℝ) * Real.sin (2 * t)
    rw [abs_of_nonneg hsin]
  rw [intervalIntegral.integral_congr hcongr]
  have hcont : Continuous (fun t : ℝ => (3 / 2 : ℝ) * Real.sin (2 * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => -(3 / 4 : ℝ) * Real.cos (2 * s))
    (f' := fun t : ℝ => (3 / 2 : ℝ) * Real.sin (2 * t))
    (fun t _ => hasDerivAt_F5_pos t)
    (hcont.intervalIntegrable Real.pi (3 * Real.pi / 2))]
  have hcos3pi : Real.cos (2 * (3 * Real.pi / 2)) = -1 := by
    rw [show 2 * (3 * Real.pi / 2) = 3 * Real.pi by ring,
      show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  have hcos2pi : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
  rw [hcos3pi, hcos2pi]
  norm_num

private lemma integral5_3 :
    (∫ t in (3 * Real.pi / 2)..(2 * Real.pi), (3 / 2 : ℝ) * |Real.sin (2 * t)|) = 3 / 2 := by
  have hcongr : Set.EqOn (fun t : ℝ => (3 / 2 : ℝ) * |Real.sin (2 * t)|)
      (fun t : ℝ => -(3 / 2 : ℝ) * Real.sin (2 * t))
      (Set.uIcc (3 * Real.pi / 2) (2 * Real.pi)) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : 3 * Real.pi / 2 ≤ 2 * Real.pi)] at ht
    have hsin := sin_two_mul_nonpos_Icc3 t ht
    change (3 / 2 : ℝ) * |Real.sin (2 * t)| =
      -(3 / 2 : ℝ) * Real.sin (2 * t)
    rw [abs_of_nonpos hsin]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hcont : Continuous (fun t : ℝ => -(3 / 2 : ℝ) * Real.sin (2 * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => (3 / 4 : ℝ) * Real.cos (2 * s))
    (f' := fun t : ℝ => -(3 / 2 : ℝ) * Real.sin (2 * t))
    (fun t _ => hasDerivAt_F5_neg t)
    (hcont.intervalIntegrable (3 * Real.pi / 2) (2 * Real.pi))]
  have hcos4pi : Real.cos (2 * (2 * Real.pi)) = 1 := by
    rw [show 2 * (2 * Real.pi) = 4 * Real.pi by ring,
      show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_two_pi]
  have hcos3pi : Real.cos (2 * (3 * Real.pi / 2)) = -1 := by
    rw [show 2 * (3 * Real.pi / 2) = 3 * Real.pi by ring,
      show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  rw [hcos4pi, hcos3pi]
  norm_num

theorem p5 : p5_stmt := by
  unfold p5_stmt
  have hfun : (fun t : ℝ => Real.sqrt ((-3 * Real.cos t ^ 2 * Real.sin t) ^ 2 +
      (3 * Real.sin t ^ 2 * Real.cos t) ^ 2)) =
      fun t : ℝ => (3 / 2 : ℝ) * |Real.sin (2 * t)| := by
    funext t
    exact integrand5_eq t
  rw [hfun]
  have hcont : Continuous (fun t : ℝ => (3 / 2 : ℝ) * |Real.sin (2 * t)|) := by fun_prop
  have h01 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  have h02 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) Real.pi)
    (hcont.intervalIntegrable (μ := volume) Real.pi (3 * Real.pi / 2))
  have h03 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (3 * Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (3 * Real.pi / 2) (2 * Real.pi))
  rw [← h03, ← h02, ← h01]
  rw [integral5_0, integral5_1, integral5_2, integral5_3]
  norm_num

end

end awesome_exams.ma127.midterm.y2018_spring_2.p5
