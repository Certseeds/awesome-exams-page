module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2021_fall.p6

open MeasureTheory
open scoped intervalIntegral

@[expose] public section

/-!
# MA101a 2021 秋 期末 第 6 题（连续凸函数的积分不等式）

原题面：设函数 $f$ 在 $[0,1]$ 上为连续凸函数。证明
$$\int_0^1 f(x)\,dx \ge f\!\left(\frac12\right).$$

形式化约定：
- “在 $[0,1]$ 上连续”写作 `ContinuousOn f (Set.Icc 0 1)`；
- “在 $[0,1]$ 上为凸函数”写作 `ConvexOn ℝ (Set.Icc 0 1) f`；
- 结论写作 `f (1 / 2) ≤ ∫ x in (0 : ℝ)..1, f x`（即 `intervalIntegral`）。
-/

/-- 第 6 题：区间 $[0,1]$ 上的连续凸函数满足 $f(1/2)\le\int_0^1 f$。 -/
abbrev p6_stmt : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) 1) →
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f →
    f (1 / 2) ≤ ∫ x in (0 : ℝ)..1, f x

end

end awesome_exams.ma101a.final.y2021_fall.p6
