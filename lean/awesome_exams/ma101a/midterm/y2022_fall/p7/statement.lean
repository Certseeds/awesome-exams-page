module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2022_fall.p7

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2022 秋 期中 第 7 题（证明题：极限存在且有限）

原题面：设 $f$ 在 $[1,+\infty)$ 上有定义。已知对任意 $a,b\in[1,+\infty)$，均有
$$f(a)+\frac{1}{a}>f(b)-\frac{1}{b}$$
证明：$\lim_{x\to+\infty}f(x)$ 存在且有限。

形式化约定：
- 函数取为全定义 `f : ℝ → ℝ`（题面只要求 $f$ 在 $[1,+\infty)$ 上有定义；$x\to+\infty$
  的极限只依赖 $f$ 在尾部 $[1,+\infty)$ 上的取值，故在全实轴上的取值不影响结论）；
- 区间 $[1,+\infty)$ 的条件写成 `1 ≤ a`、`1 ≤ b`；
- “对任意 $a,b\in[1,+\infty)$”写成 `∀ a b : ℝ, 1 ≤ a → 1 ≤ b → ...`；
- `1/a`、`1/b` 为实数除法；不等式为严格 `>`；
- “$x\to+\infty$”用实数上的 `atTop` 滤子（`Tendsto f atTop (𝓝 L)` 即 $f(x)\to L$）；
- “极限存在且有限”写成 `∃ L : ℝ, Tendsto f atTop (𝓝 L)`：`L` 为实数表示“有限”，
  不使用扩展实数 $+\infty$；
- 题面只要求证明极限存在且有限，不要求求出极限值，故用存在量词。
-/

/-- 第 7 题命题：若 $f:[1,+\infty)\to\mathbb{R}$ 满足对任意 $a,b\ge 1$ 均有
$f(a)+1/a>f(b)-1/b$，则 $\lim_{x\to+\infty}f(x)$ 存在且有限。 -/
abbrev p7_stmt : Prop :=
  ∀ (f : ℝ → ℝ),
    (∀ a b : ℝ, 1 ≤ a → 1 ≤ b → f a + 1 / a > f b - 1 / b) →
    ∃ L : ℝ, Tendsto f atTop (𝓝 L)

end

end awesome_exams.ma101a.midterm.y2022_fall.p7
