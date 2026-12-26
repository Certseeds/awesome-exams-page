module

public import awesome_exams.ma101a.final.y2025_fall.p3.statement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2025_fall.p3

open Set MeasureTheory

public section

/-- 第 3 题：Hermite–Hadamard 不等式。
左端由凸性对 $x$ 与 $a+b-x$ 取中点并积分；右端由凸函数图像位于连接端点的弦下方。 -/
theorem p3 : p3_stmt := by
  intro a b f hab hconv hfint
  rcases hconv with ⟨_hconvset, hconvfun⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hle : a ≤ b := hab.le
  have hane : b - a ≠ 0 := hba.ne'
  have hmid_mem : (a + b) / 2 ∈ Set.Icc a b := by
    constructor <;> linarith
  -- 反向函数 x ↦ a + b - x 的区间可积性
  have hfrev_int : IntervalIntegrable (fun x : ℝ => f (a + b - x)) volume a b := by
    have h0 := hfint.comp_sub_left (a + b)
    have h1 : IntervalIntegrable (fun x : ℝ => f (a + b - x)) volume b a := by
      simpa [show a + b - a = b by ring, show a + b - b = a by ring] using h0
    exact h1.symm
  -- 左不等式：逐点 2 f((a+b)/2) ≤ f(x) + f(a+b-x)
  have hpoint_left : ∀ x ∈ Set.Icc a b,
      2 * f ((a + b) / 2) ≤ f x + f (a + b - x) := by
    intro x hx
    have hrev : a + b - x ∈ Set.Icc a b := by
      constructor <;> linarith [hx.1, hx.2]
    have hcv : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (a + b - x)) ≤
        (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f (a + b - x) :=
      hconvfun (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) hx hrev
        (by norm_num) (by norm_num) (by norm_num)
    have hmid_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (a + b - x) = (a + b) / 2 := by
      simp [smul_eq_mul]
      ring
    rw [hmid_eq] at hcv
    simp only [smul_eq_mul] at hcv
    linarith
  have hg_int : IntervalIntegrable (fun _ : ℝ => 2 * f ((a + b) / 2)) volume a b :=
    intervalIntegrable_const
  have hh_int : IntervalIntegrable (fun x : ℝ => f x + f (a + b - x)) volume a b :=
    hfint.add hfrev_int
  have hmono_left := intervalIntegral.integral_mono_on hle hg_int hh_int hpoint_left
  have hg_calc : (∫ x in a..b, (2 * f ((a + b) / 2) : ℝ)) =
      (b - a) * (2 * f ((a + b) / 2)) := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hh_calc : (∫ x in a..b, f x + f (a + b - x)) =
      2 * ∫ x in a..b, f x := by
    rw [intervalIntegral.integral_add hfint hfrev_int]
    rw [intervalIntegral.integral_comp_sub_left f (a + b)]
    have hcomp : (∫ x in a + b - b..a + b - a, f x) = ∫ x in a..b, f x := by
      rw [show a + b - b = a by ring, show a + b - a = b by ring]
    rw [hcomp]
    ring
  rw [hg_calc, hh_calc] at hmono_left
  -- 除以 2(b-a)
  have hleft : f ((a + b) / 2) ≤ (1 / (b - a)) * ∫ x in a..b, f x := by
    rw [one_div, inv_mul_eq_div]
    apply (le_div_iff₀ hba).mpr
    nlinarith
  -- 右不等式：弦函数
  let t : ℝ → ℝ := fun x => (x - a) / (b - a)
  let ell : ℝ → ℝ := fun x =>
    ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b
  have hpoint_right : ∀ x ∈ Set.Icc a b, f x ≤ ell x := by
    intro x hx
    have ht0 : 0 ≤ t x := div_nonneg (by linarith [hx.1]) hba.le
    have ht1 : t x ≤ 1 := by
      rw [div_le_one hba]
      linarith [hx.2]
    have hcv : f ((1 - t x) • a + t x • b) ≤
        (1 - t x) • f a + t x • f b :=
      hconvfun (a := 1 - t x) (b := t x)
        (x := a) (by constructor <;> linarith)
        (y := b) (by constructor <;> linarith)
        (by linarith) ht0 (by ring)
    have hpt : (1 - t x) • a + t x • b = x := by
      simp only [t, smul_eq_mul]
      field_simp [hane]
      ring
    rw [hpt] at hcv
    simp only [smul_eq_mul] at hcv
    have hsa : (1 - t x) * f a = ((b - x) / (b - a)) * f a := by
      simp only [t]
      field_simp [hane]
      ring
    have hsb : t x * f b = ((x - a) / (b - a)) * f b := rfl
    rw [hsa, hsb] at hcv
    exact hcv
  have hell_int : IntervalIntegrable ell volume a b := by
    have hcont : Continuous ell := by
      unfold ell
      fun_prop
    exact hcont.intervalIntegrable a b
  have hmono_right := intervalIntegral.integral_mono_on hle hfint hell_int hpoint_right
  -- 计算弦函数的积分
  let c1 : ℝ := (f b - f a) / (b - a)
  let c0 : ℝ := (b * f a - a * f b) / (b - a)
  have hell_affine : ∀ x : ℝ, ell x = c1 * x + c0 := by
    intro x
    simp only [ell, c1, c0]
    field_simp [hane]
    ring
  have hell_calc : (∫ x in a..b, ell x) = (b - a) * (f a + f b) / 2 := by
    have h1 : IntervalIntegrable (fun x : ℝ => c1 * x) volume a b :=
      (continuous_const.mul continuous_id).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun _ : ℝ => c0) volume a b :=
      intervalIntegrable_const
    have heq : ell = fun x : ℝ => c1 * x + c0 := funext hell_affine
    rw [heq, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul, c1, c0]
    field_simp [hane]
    ring
  rw [hell_calc] at hmono_right
  -- 右端结论
  have hright : (1 / (b - a)) * ∫ x in a..b, f x ≤ (f a + f b) / 2 := by
    rw [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ hba).mpr
    have : (∫ x in a..b, f x) * 2 ≤ (b - a) * (f a + f b) := by
      nlinarith
    linarith
  exact ⟨hleft, hright⟩

end

end awesome_exams.ma101a.final.y2025_fall.p3
