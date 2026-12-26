module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p1_4

@[expose] public section

/-!
# 2019 秋 MA117 期中 第 1-4 题

题面：`f` 在 `[-1, 1]` 上连续且为偶函数，则
`g (x) = ∫₀ˣ f (t) dt` 在 `[-1, 1]` 上是奇函数且可导。

判断：真（官方答案 TRUE）。
`g (-x) = -g x` 由偶函数性质与积分换元得到；
区间可导性按 `DifferentiableOn` 理解
（端点为 `DifferentiableWithinAt`）。
-/

/-- 第 1-4 题：偶函数的变上限积分是奇函数且在 `[-1, 1]` 上可导。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (f : ℝ → ℝ),
    ContinuousOn f (Set.Icc (-1 : ℝ) 1) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, f (-x) = f x) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
          (∫ t in (0 : ℝ)..(-x), f t) = -(∫ t in (0 : ℝ)..x, f t)) ∧
        DifferentiableOn ℝ (fun x => ∫ t in (0 : ℝ)..x, f t) (Set.Icc (-1 : ℝ) 1)

end

end awesome_exams.ma117.midterm.y2019_fall.p1_4
