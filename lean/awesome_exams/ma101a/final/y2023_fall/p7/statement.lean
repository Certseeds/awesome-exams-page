module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p7

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 7 题（本题满分 10 分）

原题面：设 $f(x)$ 在 $[0,1]$ 上有连续的导数，且
$$\int_0^1 f(x)\,dx=f(1)-1.$$
- 7-1：求积分 $\int_0^1 x f'(x)\,dx$ 的值；
- 7-2：证明：存在 $x\in(0,1)$，使得 $f'(x)=\frac1x$。

形式化约定：

- “$f$ 在 $[0,1]$ 上有连续的导数” 编码为
  `ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1)`。
- 条件 $\int_0^1 f(x)\,dx=f(1)-1$ 编码为
  `∫ x in (0 : ℝ)..1, f x = f 1 - 1`。
- 7-1 的结论编码为 `∫ x in (0 : ℝ)..1, x * deriv f x = 1`。
- 7-2 的结论编码为
  `∃ x ∈ Set.Ioo (0 : ℝ) 1, deriv f x = 1 / x`。
- 对 7-1 使用分部积分；对 7-2 考察连续函数 $x f'(x)-1$，其积分为 $0$，
  且在 $x=0$ 处为 $-1$，结合介值定理得到 $(0,1)$ 内的零点。
-/

/-- 7-1：在题设条件下 $\int_0^1 x f'(x)\,dx=1$。 -/
abbrev p7_1_stmt : Prop :=
  ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1) →
    (∫ x in (0 : ℝ)..1, f x = f 1 - 1) →
    ∫ x in (0 : ℝ)..1, x * deriv f x = 1

/-- 7-2：存在 $x\in(0,1)$ 使得 $f'(x)=1/x$。 -/
abbrev p7_2_stmt : Prop :=
  ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1) →
    (∫ x in (0 : ℝ)..1, f x = f 1 - 1) →
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, deriv f x = 1 / x

/-- 第 7 题：两个小题的结论同时成立。 -/
abbrev p7_stmt : Prop :=
  p7_1_stmt ∧ p7_2_stmt

end

end awesome_exams.ma101a.final.y2023_fall.p7
