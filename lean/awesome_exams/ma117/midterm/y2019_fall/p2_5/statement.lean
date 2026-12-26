module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p2_5

open MeasureTheory

@[expose] public section

/-!
# 2019 秋 MA117 期中 第 2-5 题（选择题）

原题面：设 $f(x)>0$、$f'(x)>0$、$f''(x)>0$ 对一切 $x \in [a,b]$ 成立。
记 $M=\int_a^b f(x)\,dx$，$N=f(a)(b-a)$，
$P=\frac{f(a)+f(b)}{2}(b-a)$。则

- (A) $N<P<M$
- (B) $N<M<P$
- (C) $M<N<P$
- (D) $M<P<N$

官方答案：B（`N < M < P`）。

建模说明：
- 原题默认区间非退化（`a < b`），此处显式补充 `a < b` 前提；
  同时要求 `ContinuousOn f (Set.Icc a b)` 以保证区间可积与端点性态良好
  （端点连续性使开区间导数正可推出闭区间严格单调）。
- 几何意义：`f` 严格递增给出矩形下界 `N < M`（左端点最低）；
  `f` 严格下凸（二阶导为正）使曲线严格位于弦下方，
  从而积分严格小于梯形面积，即 `M < P`。
-/

/-- 第 2-5 题：题设条件下 `N < M` 且 `M < P`（选项 B）。 -/
abbrev p2_5_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ),
    a < b →
      ContinuousOn f (Set.Icc a b) →
        (∀ x ∈ Set.Ioo a b, 0 < deriv f x) →
          (∀ x ∈ Set.Ioo a b, 0 < deriv (deriv f) x) →
          f a * (b - a) < (∫ x in a..b, f x) ∧
            (∫ x in a..b, f x) < ((f a + f b) / 2) * (b - a)

end

end awesome_exams.ma117.midterm.y2019_fall.p2_5
