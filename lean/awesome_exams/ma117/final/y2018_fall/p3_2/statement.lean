module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p3_2

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA117 2018 秋 期末 选择题 3-2

原题面：Let the function $f(x)$ be positive and continuous on $[a,b]$. Then
the number of roots of the equation
$$\int_a^x f(t)\,dt+\int_b^x f(t)\,dt=0$$
in $(a,b)$ is $\underline{\quad\quad\quad}$.
- (A) $0$；
- (B) $1$；
- (C) $2$；
- (D) $3$。

正确选项为 **(B)**，即 $(a,b)$ 内恰有 $1$ 个根。

计算：令
$$F(x)=\int_a^x f(t)\,dt+\int_b^x f(t)\,dt
  =2\int_a^x f(t)\,dt-\int_a^b f(t)\,dt.$$
由 $f$ 连续且 $f>0$，$F$ 连续且
$F'(x)=2f(x)>0$，故 $F$ 在 $[a,b]$ 上严格递增；又
$$F(a)=-\int_a^b f(t)\,dt<0,\qquad
  F(b)=\int_a^b f(t)\,dt>0.$$
由介值定理与严格单调性，$F$ 在 $(a,b)$ 内恰有一个零点，即原方程在 $(a,b)$
内恰有 $1$ 个根。

形式化约定：

- “$f$ 在 $[a,b]$ 上连续且为正”写成 `ContinuousOn f (Set.Icc a b)` 与
  `∀ x ∈ Set.Icc a b, 0 < f x`，并加 $a<b$；
- 命题使用 `∃!` 断言在开区间 `Set.Ioo a b` 内存在唯一零点：
  `∃! x : ℝ, x ∈ Set.Ioo a b ∧ ((∫ t in a..x, f t) + (∫ t in b..x, f t) = 0)`。
  两个区间积分各自加括号，避免逗号后的被积表达式吞并加号。 -/

/-- 第 3-2 题（正确选项 B）：对任意 $a<b$ 及在 $[a,b]$ 上正且连续的函数 $f$，
方程 $\int_a^x f+\int_b^x f=0$ 在 $(a,b)$ 内恰有一个根。 -/
abbrev p3_2_stmt : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ),
    a < b →
    ContinuousOn f (Set.Icc a b) →
    (∀ x : ℝ, x ∈ Set.Icc a b → 0 < f x) →
    ∃! x : ℝ, x ∈ Set.Ioo a b ∧
      ((∫ t in a..x, f t) + (∫ t in b..x, f t) = 0)

end

end awesome_exams.ma117.final.y2018_fall.p3_2
