module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

open MeasureTheory

namespace awesome_exams.ma117.midterm.y2020_fall.p9

@[expose] public section

/-!
# 2020 秋 MA117 期中 第九大题

题面：设 `f` 在 `[0, 1]` 上连续，证明存在 `c ∈ (0, 1)` 使得 `f(c) = ∫₀¹ f(x) dx`。

证明思路：令 `g(x) = ∫₀^x f(t) dt`，`g` 在 `[0, 1]` 连续、`(0, 1)` 可导，对 `g` 用 Rolle 定理即得
开区间内的 `c ∈ (0, 1)` 使 `g'(c) = g(1) - g(0) = ∫₀¹ f(x) dx`。
-/

/-- 第 9 题：连续函数在 `[0, 1]` 上的积分均值点可取在开区间 `(0, 1)` 内。 -/
abbrev p9_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    ContinuousOn f (Set.Icc 0 1) →
      ∃ c ∈ Set.Ioo (0 : ℝ) 1, f c = ∫ x in (0 : ℝ)..1, f x

end

end awesome_exams.ma117.midterm.y2020_fall.p9
