module

public import awesome_exams.ma117.midterm.y2021_fall.p6.statement
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p6

open MeasureTheory Set

public section

private lemma p6_1_aux :
    ∫ x in (-Real.pi / 2)..(Real.pi / 2),
      Real.sqrt (Real.cos x - Real.cos x ^ 3) = 4 / 3 := by
  let f : ℝ → ℝ := fun x => Real.sqrt (Real.cos x - Real.cos x ^ 3)
  change ∫ x in (-Real.pi / 2)..(Real.pi / 2), f x = 4 / 3
  let g : ℝ → ℝ := fun x => Real.sqrt (Real.cos x) * Real.sin x
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have heven : ∀ x : ℝ, f (-x) = f x := by
    intro x
    dsimp only [f]
    rw [Real.cos_neg]
  have hint_left : IntervalIntegrable f volume (-Real.pi / 2) 0 :=
    hf_cont.intervalIntegrable _ _
  have hint_right : IntervalIntegrable f volume 0 (Real.pi / 2) :=
    hf_cont.intervalIntegrable _ _
  have hneg : ∫ x in (-Real.pi / 2)..(0 : ℝ), f x = ∫ x in (0 : ℝ)..(Real.pi / 2), f x := by
    calc ∫ x in (-Real.pi / 2)..(0 : ℝ), f x
        = ∫ x in (-Real.pi / 2)..(0 : ℝ), f (-x) := by
          apply intervalIntegral.integral_congr
          intro x _
          exact (heven x).symm
      _ = ∫ x in (0 : ℝ)..(Real.pi / 2), f x := by
          have h := intervalIntegral.integral_comp_neg
            (f := f) (a := (-Real.pi / 2)) (b := (0 : ℝ))
          simpa only [neg_zero, neg_neg, neg_div] using h
  have hrewrite (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (Real.pi / 2)) :
      f x = g x := by
    have hcos : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1],
        by linarith [Real.pi_pos, hx.2]⟩
    have hsin : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_mem_Icc ⟨hx.1, by linarith [Real.pi_pos, hx.2]⟩
    have hsq : Real.cos x - Real.cos x ^ 3 = Real.cos x * Real.sin x ^ 2 := by
      have := Real.sin_sq_add_cos_sq x
      nlinarith
    dsimp only [f, g]
    rw [hsq, Real.sqrt_mul hcos, Real.sqrt_sq hsin]
  have hcongr : EqOn f g (uIcc (0 : ℝ) (Real.pi / 2)) := by
    intro x hx
    rw [uIcc_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2)] at hx
    exact hrewrite x hx
  have hmain : ∫ x in (0 : ℝ)..(Real.pi / 2), f x = 2 / 3 := by
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun x => -(2 / 3) * (Real.cos x) ^ ((3 : ℝ) / 2)
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt F (g x) x := by
      intro x _
      have hrpow : Real.cos x ^ ((3 : ℝ) / 2 - 1) = Real.sqrt (Real.cos x) := by
        rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have h1 : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
      have h2 : HasDerivAt (fun y : ℝ => y ^ ((3 : ℝ) / 2))
          (((3 : ℝ) / 2) * Real.cos x ^ ((3 : ℝ) / 2 - 1)) (Real.cos x) :=
        Real.hasDerivAt_rpow_const (x := Real.cos x) (p := (3 : ℝ) / 2)
          (Or.inr (by norm_num))
      have hcomp := (h2.comp x h1).const_mul (-(2 / 3))
      convert hcomp using 1
      · dsimp only [F, Function.comp_def]
      · rw [hrpow]
        dsimp only [g]
        ring
    have hint_g : IntervalIntegrable g volume (0 : ℝ) (Real.pi / 2) :=
      hg_cont.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
    dsimp only [F]
    rw [Real.cos_pi_div_two, Real.cos_zero,
      Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0), Real.one_rpow]
    norm_num
  calc ∫ x in (-Real.pi / 2)..(Real.pi / 2), f x
      = (∫ x in (-Real.pi / 2)..(0 : ℝ), f x) + (∫ x in (0 : ℝ)..(Real.pi / 2), f x) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
    _ = (∫ x in (0 : ℝ)..(Real.pi / 2), f x) + (∫ x in (0 : ℝ)..(Real.pi / 2), f x) :=
        congrArg (fun t => t + ∫ x in (0 : ℝ)..(Real.pi / 2), f x) hneg
    _ = 2 * (∫ x in (0 : ℝ)..(Real.pi / 2), f x) := (two_mul _).symm
    _ = 2 * (2 / 3) := by rw [hmain]
    _ = 4 / 3 := by norm_num

theorem p6_1 : p6_1_stmt := by
  unfold p6_1_stmt
  simpa using p6_1_aux

theorem p6_2 : p6_2_stmt := by
  unfold p6_2_stmt
  let G : ℝ → ℝ := fun x =>
    (1 / 6) * (2 * x + 1) * Real.sqrt (2 * x + 1) + (1 / 2) * Real.sqrt (2 * x + 1)
  have hderiv : ∀ x ∈ uIcc (3 / 2 : ℝ) 4,
      HasDerivAt G ((x + 1) / Real.sqrt (2 * x + 1)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (3 / 2 : ℝ) ≤ 4)] at hx
    have hpos : 0 < 2 * x + 1 := by linarith [hx.1]
    have hsqrt_pos : 0 < Real.sqrt (2 * x + 1) := Real.sqrt_pos.mpr hpos
    have hlinear : HasDerivAt (fun x : ℝ => 2 * x + 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).add_const 1
    have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (2 * x + 1))
        (1 / Real.sqrt (2 * x + 1)) x := by
      have h0 := (Real.hasDerivAt_sqrt (x := 2 * x + 1) (ne_of_gt hpos)).comp x hlinear
      have h0' : HasDerivAt (fun x : ℝ => Real.sqrt (2 * x + 1))
          ((1 / (2 * Real.sqrt (2 * x + 1))) * 2) x := by
        simpa only [Function.comp_def] using h0
      convert h0' using 1
      field_simp [hsqrt_pos.ne']
    have hprod : HasDerivAt (fun x : ℝ => (2 * x + 1) * Real.sqrt (2 * x + 1))
        (3 * Real.sqrt (2 * x + 1)) x := by
      have h0 := hlinear.mul hsqrt
      convert h0 using 1
      field_simp [hsqrt_pos.ne']
      rw [Real.sq_sqrt (le_of_lt hpos)]
      ring
    have hG := (hprod.const_mul (1 / 6)).add (hsqrt.const_mul (1 / 2))
    convert hG using 1
    · ext y
      simp only [G, Pi.add_apply]
      ring
    · set s : ℝ := Real.sqrt (2 * x + 1) with hs_def
      have hs_pos : 0 < s := by rw [hs_def]; exact hsqrt_pos
      have hs_sq : s ^ 2 = 2 * x + 1 := by rw [hs_def]; exact Real.sq_sqrt (le_of_lt hpos)
      field_simp [hs_pos.ne']
      nlinarith [hs_sq]
  have hint : IntervalIntegrable (fun x : ℝ => (x + 1) / Real.sqrt (2 * x + 1))
      volume (3 / 2 : ℝ) 4 := by
    have hcont : ContinuousOn (fun x : ℝ => (x + 1) / Real.sqrt (2 * x + 1))
        (Icc (3 / 2 : ℝ) 4) := by
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro x hx
        exact (Real.sqrt_pos.mpr (by linarith [hx.1])).ne'
    exact hcont.intervalIntegrable_of_Icc (by norm_num : (3 / 2 : ℝ) ≤ 4)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h9 : Real.sqrt (2 * (4 : ℝ) + 1) = 3 := by
    rw [show (2 * (4 : ℝ) + 1) = 3 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
    norm_num
  have h4 : Real.sqrt (2 * (3 / 2 : ℝ) + 1) = 2 := by
    rw [show (2 * (3 / 2 : ℝ) + 1) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
    norm_num
  dsimp only [G]
  rw [h9, h4]
  norm_num

end

end awesome_exams.ma117.midterm.y2021_fall.p6
