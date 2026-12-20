module

public import awesome_exams.ma117.final.y2022_fall.p4.statement
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p4

open MeasureTheory

public section

private lemma mem_Icc_of_mem_uIcc12 {x : ℝ} (hx : x ∈ Set.uIcc (1 : ℝ) 2) :
    1 ≤ x ∧ x ≤ 2 := by
  rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
  simpa using hx

private lemma mem_Icc_of_mem_uIcc23 {x : ℝ} (hx : x ∈ Set.uIcc (2 : ℝ) 3) :
    2 ≤ x ∧ x ≤ 3 := by
  rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hx
  simpa using hx

private lemma curve4_nonpos {x : ℝ} (hx : x ∈ Set.uIcc (1 : ℝ) 2) :
    curve4 x ≤ 0 := by
  obtain ⟨h1, h2⟩ := mem_Icc_of_mem_uIcc12 hx
  unfold curve4
  have : x * (x - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith [this]

private lemma curve4_nonneg {x : ℝ} (hx : x ∈ Set.uIcc (2 : ℝ) 3) :
    0 ≤ curve4 x := by
  obtain ⟨h1, h2⟩ := mem_Icc_of_mem_uIcc23 hx
  unfold curve4
  have : x * (x - 2) ≥ 0 := mul_nonneg (by linarith) (by linarith)
  nlinarith [this]

private lemma abs_curve4_12 {x : ℝ} (hx : x ∈ Set.uIcc (1 : ℝ) 2) :
    |curve4 x| = 2 * x - x ^ 2 := by
  rw [abs_of_nonpos (curve4_nonpos hx)]
  unfold curve4
  ring

private lemma abs_curve4_23 {x : ℝ} (hx : x ∈ Set.uIcc (2 : ℝ) 3) :
    |curve4 x| = x ^ 2 - 2 * x := by
  rw [abs_of_nonneg (curve4_nonneg hx)]
  rfl

private lemma hasDerivAt_F1 (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2 - t ^ 3 / 3) (2 * x - x ^ 2) x := by
  have h := (hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 3 x).div_const 3)
  convert h using 1
  norm_num

private lemma hasDerivAt_F2 (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 3 / 3 - t ^ 2) (x ^ 2 - 2 * x) x := by
  have h := ((hasDerivAt_pow 3 x).div_const 3).sub (hasDerivAt_pow 2 x)
  convert h using 1
  norm_num

private lemma hasDerivAt_F3 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t ^ 3 - t ^ 4 / 4)
      (2 * x ^ 2 - x ^ 3) x := by
  have h := ((hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)).sub
    ((hasDerivAt_pow 4 x).div_const 4)
  convert h using 1
  norm_num
  ring

private lemma hasDerivAt_F4 (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 4 / 4 - (2 / 3 : ℝ) * t ^ 3)
      (x ^ 3 - 2 * x ^ 2) x := by
  have h := ((hasDerivAt_pow 4 x).div_const 4).sub
    ((hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ))
  convert h using 1
  norm_num
  ring

private lemma integral_FTC {a b : ℝ} {F f : ℝ → ℝ}
    (hF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (f x) x)
    (hf : Continuous f) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf.intervalIntegrable a b)

private lemma mem_region4_iff (x y : ℝ) :
    (x, y) ∈ region4 ↔
      1 ≤ x ∧ x ≤ 3 ∧ min 0 (curve4 x) ≤ y ∧ y ≤ max 0 (curve4 x) := by
  unfold region4
  simp only [Set.mem_ofPred_eq]
  rcases le_total 0 (curve4 x) with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rintro ⟨h1, h3, ⟨hc, hy0⟩ | ⟨hy0, hyc⟩⟩
      · exact ⟨h1, h3, by linarith, by linarith⟩
      · exact ⟨h1, h3, hy0, hyc⟩
    · rintro ⟨h1, h3, hy0, hyc⟩
      exact ⟨h1, h3, Or.inr ⟨hy0, hyc⟩⟩
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · rintro ⟨h1, h3, ⟨hc, hy0⟩ | ⟨hy0, hyc⟩⟩
      · exact ⟨h1, h3, hc, hy0⟩
      · exact ⟨h1, h3, by linarith, by linarith⟩
    · rintro ⟨h1, h3, hc, hy0⟩
      exact ⟨h1, h3, Or.inl ⟨hc, hy0⟩⟩

private lemma max_sub_min_curve4 (x : ℝ) :
    max 0 (curve4 x) - min 0 (curve4 x) = |curve4 x| := by
  rcases le_total 0 (curve4 x) with h | h
  · rw [max_eq_right h, min_eq_left h, sub_zero, abs_of_nonneg h]
  · rw [max_eq_left h, min_eq_right h, zero_sub, abs_of_nonpos h]

theorem p4_1 : p4_1_stmt := by
  unfold p4_1_stmt
  refine ⟨mem_region4_iff, max_sub_min_curve4, ?_⟩
  have hsplit :
      ∫ x in (1 : ℝ)..3, |curve4 x| =
        (∫ x in (1 : ℝ)..2, |curve4 x|) + (∫ x in (2 : ℝ)..3, |curve4 x|) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (((continuous_abs.comp (by unfold curve4; fun_prop)).intervalIntegrable 1 2))
      (((continuous_abs.comp (by unfold curve4; fun_prop)).intervalIntegrable 2 3))).symm
  have h12 : (∫ x in (1 : ℝ)..2, |curve4 x|) = 2 / 3 := by
    have hcongr : (∫ x in (1 : ℝ)..2, |curve4 x|) =
        ∫ x in (1 : ℝ)..2, (2 * x - x ^ 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact abs_curve4_12 hx
    rw [hcongr]
    rw [integral_FTC (F := fun t : ℝ => t ^ 2 - t ^ 3 / 3)
      (f := fun t : ℝ => 2 * t - t ^ 2) (fun x _ => hasDerivAt_F1 x)
      (by fun_prop)]
    norm_num
  have h23 : (∫ x in (2 : ℝ)..3, |curve4 x|) = 4 / 3 := by
    have hcongr : (∫ x in (2 : ℝ)..3, |curve4 x|) =
        ∫ x in (2 : ℝ)..3, (x ^ 2 - 2 * x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact abs_curve4_23 hx
    rw [hcongr]
    rw [integral_FTC (F := fun t : ℝ => t ^ 3 / 3 - t ^ 2)
      (f := fun t : ℝ => t ^ 2 - 2 * t) (fun x _ => hasDerivAt_F2 x)
      (by fun_prop)]
    norm_num
  rw [hsplit, h12, h23]
  norm_num

theorem p4_2 : p4_2_stmt := by
  unfold p4_2_stmt
  have hint12 : IntervalIntegrable (fun x : ℝ => x * |curve4 x|) volume 1 2 := by
    apply Continuous.intervalIntegrable
    unfold curve4
    fun_prop
  have hint23 : IntervalIntegrable (fun x : ℝ => x * |curve4 x|) volume 2 3 := by
    apply Continuous.intervalIntegrable
    unfold curve4
    fun_prop
  have hsplit :
      ∫ x in (1 : ℝ)..3, x * |curve4 x| =
        (∫ x in (1 : ℝ)..2, x * |curve4 x|) + (∫ x in (2 : ℝ)..3, x * |curve4 x|) := by
    exact (intervalIntegral.integral_add_adjacent_intervals hint12 hint23).symm
  have h12 : (∫ x in (1 : ℝ)..2, x * |curve4 x|) = 11 / 12 := by
    have hcongr : (∫ x in (1 : ℝ)..2, x * |curve4 x|) =
        ∫ x in (1 : ℝ)..2, (2 * x ^ 2 - x ^ 3) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [abs_curve4_12 hx]
      ring
    rw [hcongr]
    rw [integral_FTC (F := fun t : ℝ => (2 / 3 : ℝ) * t ^ 3 - t ^ 4 / 4)
      (f := fun t : ℝ => 2 * t ^ 2 - t ^ 3) (fun x _ => hasDerivAt_F3 x)
      (by fun_prop)]
    norm_num
  have h23 : (∫ x in (2 : ℝ)..3, x * |curve4 x|) = 43 / 12 := by
    have hcongr : (∫ x in (2 : ℝ)..3, x * |curve4 x|) =
        ∫ x in (2 : ℝ)..3, (x ^ 3 - 2 * x ^ 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [abs_curve4_23 hx]
      ring
    rw [hcongr]
    rw [integral_FTC (F := fun t : ℝ => t ^ 4 / 4 - (2 / 3 : ℝ) * t ^ 3)
      (f := fun t : ℝ => t ^ 3 - 2 * t ^ 2) (fun x _ => hasDerivAt_F4 x)
      (by fun_prop)]
    norm_num
  rw [hsplit, h12, h23]
  ring

theorem p4 : p4_stmt := ⟨p4_1, p4_2⟩

end

end awesome_exams.ma117.final.y2022_fall.p4
