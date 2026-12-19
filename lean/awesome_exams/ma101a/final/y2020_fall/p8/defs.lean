module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p8

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 8 题（解答题）的给定条件

原题面：定义在 $\mathbb{R}$ 上的函数 $f$ 恒正、可导，满足
$f(0)=1$，且 $|f'(x)|\le \frac{1}{f(x)}$ 对所有 $x\in\mathbb{R}$ 成立。
求 $f(2020)$ 可能取到的最大值（答案为 $\sqrt{4041}$）。

形式化约定：
- `Admissible f` 编码题目条件：
  1. $f(x)>0$ 对一切实数 $x$ 成立；
  2. `Differentiable ℝ f`（$f$ 在 $\mathbb{R}$ 上处处可导）；
  3. $f(0)=1$；
  4. $|f'(x)|\le 1/f(x)$ 对一切实数 $x$ 成立（用 `deriv f x` 表示导数）。
-/

/-- 第 8 题中的可行函数条件：恒正、可导、$f(0)=1$ 且
$|f'(x)|\le 1/f(x)$。 -/
def Admissible (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < f x) ∧
  Differentiable ℝ f ∧
  f 0 = 1 ∧
  ∀ x : ℝ, |deriv f x| ≤ 1 / f x

end

end awesome_exams.ma101a.final.y2020_fall.p8
