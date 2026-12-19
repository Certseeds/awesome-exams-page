module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p5

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 5 题（本题满分 10 分）

原题面：设 $f(x)$ 定义在 $(-\infty,+\infty)$ 上，且在 $(-\infty,+\infty)$ 上有
连续的二阶导数。已知对任意实数 $x$，均有 $f(x)\le0,\ f''(x)\ge0$。
证明：$f$ 恒为常数。

形式化约定：

- “二阶连续可导”编码为 `ContDiff ℝ 2 f`。
- “$f(x)\le0$” 编码为 `∀ x, f x ≤ 0`。
- “$f''(x)\ge0$” 编码为 `∀ x, 0 ≤ deriv (deriv f) x`。
- “$f$ 恒为常数”编码为 `∃ c : ℝ, ∀ x : ℝ, f x = c`。
-/

/-- 第 5 题命题：二阶连续可导、恒非正且二阶导数非负的函数必为常数。 -/
abbrev p5_stmt : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 2 f →
    (∀ x : ℝ, f x ≤ 0) →
    (∀ x : ℝ, 0 ≤ deriv (deriv f) x) →
    ∃ c : ℝ, ∀ x : ℝ, f x = c

end

end awesome_exams.ma101a.final.y2023_fall.p5
