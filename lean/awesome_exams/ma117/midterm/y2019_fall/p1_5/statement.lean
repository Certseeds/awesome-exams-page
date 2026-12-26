module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p1_5

@[expose] public section

/-!
# 2019 秋 MA117 期中 第 1-5 题

题面：`f` 是 `ℝ` 上连续周期函数（周期为 `T`），
则 `g (x) = ∫₀ˣ f (t) dt` 也是周期为 `T` 的周期函数。

判断：假（官方答案 FALSE）。
反例：取非零常值函数 `f = 1` 与 `T = 1`，
则 `∫₀ˣ 1 dt = x` 不是周期函数（缺少条件 `∫₀ᵀ f = 0`）。
命题写成原全称命题的否定：
存在连续周期函数使其积分函数不保持周期。
-/

/-- 第 1-5 题：连续周期函数的积分函数未必同周期（反例存在）。 -/
abbrev p1_5_stmt : Prop :=
  ∃ (f : ℝ → ℝ) (T : ℝ),
    Continuous f ∧ 0 < T ∧ (∀ x : ℝ, f (x + T) = f x) ∧
      ¬ (∀ x : ℝ, (∫ t in (0 : ℝ)..(x + T), f t) = (∫ t in (0 : ℝ)..x, f t))

end

end awesome_exams.ma117.midterm.y2019_fall.p1_5
