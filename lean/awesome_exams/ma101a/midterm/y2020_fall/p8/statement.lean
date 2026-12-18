module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p8

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 8 题（证明题：二阶导数的中值公式）

原题面：设 $f$ 在 $[a, b]$ 上连续，在 $(a, b)$ 上有二阶导数，且 $f(a) = f(b) = 0$。
设 $x_0 \in (a, b)$，证明：存在 $\xi \in (a, b)$ 满足
$f''(\xi) = \dfrac{2 f(x_0)}{(x_0 - a)(x_0 - b)}$。

形式化约定：
- $a, b$ 取为实数 `a b : ℝ`，以 `a < b` 为前提（保证 $[a,b]$ 非退化、$(a,b)$ 非空）；
  函数取 `f : ℝ → ℝ`；$x_0$ 取 `x0 : ℝ`；
- “$f$ 在 $[a,b]$ 上连续”写成 `ContinuousOn f (Set.Icc a b)`；
- “$f$ 在 $(a,b)$ 上有二阶导数”写成两条前提：
  `DifferentiableOn ℝ f (Set.Ioo a b)`（$f$ 在 $(a,b)$ 上逐点可导，即一阶导数处处存在）
  与 `DifferentiableOn ℝ (deriv f) (Set.Ioo a b)`（导函数 `deriv f` 在 $(a,b)$ 上逐点可导）。
  在 Mathlib 中 `deriv f` 是全局定义的导数，在不可导点处按约定取 `0`，因此单靠
  `DifferentiableOn ℝ (deriv f) (Set.Ioo a b)` 并不能保证 `f` 本身可导（例如 `deriv f`
  可能恒为 0 而 `f` 处处不可导），故必须同时保留一阶可导前提；两条合起来才精确表达
  “$f$ 在 $(a,b)$ 上有二阶导数”。在开区间 $(a,b)$ 上，`DifferentiableOn ℝ f (Set.Ioo a b)`
  与“对每个 $x \in (a,b)$ 有 `DifferentiableAt ℝ f x`”等价，即逐点可导；
  在此前提下 `deriv (deriv f) ξ` 就是通常意义下的二阶导数 $f''(\xi)$；
- “$f(a) = f(b) = 0$”写成 `f a = 0` 与 `f b = 0` 两条前提；
- “$x_0 \in (a, b)$”写成 `x0 ∈ Set.Ioo a b`，作为结论前的假设
  （即对任意 `x0 ∈ Set.Ioo a b` 证明存在性）；
- 结论“存在 $\xi \in (a, b)$ 满足 $f''(\xi) = \frac{2 f(x_0)}{(x_0-a)(x_0-b)}$”写成
  `∃ ξ ∈ Set.Ioo a b, deriv (deriv f) ξ = 2 * f x0 / ((x0 - a) * (x0 - b))`：
  `Set.Ioo a b` 严格限定 $\xi \in (a,b)$（不含端点）；
  分母按题面顺序取 `(x0 - a) * (x0 - b)`（因 $a < x_0 < b$，该乘积为负，右端符号由此决定，
  未改写成 `(a - x0)` 或 `(b - x0)` 等）；
- 量词顺序：对任意 `a b : ℝ`（`a < b`）与任意 `f : ℝ → ℝ`，在连续、一阶可导、二阶可导、
  `f a = 0`、`f b = 0` 的前提下，对任意 `x0 ∈ Set.Ioo a b`，存在 `ξ ∈ Set.Ioo a b`
  使等式成立；
- 命题为真：这是二阶导数的中值定理（二阶差商形式）。由 $f(a)=f(b)=0$ 与
  $x_0 \in (a,b)$，二阶差商 $f[a, x_0, b] = \frac{f(x_0)}{(x_0-a)(x_0-b)}$；
  对 $f$ 在节点 $a, x_0, b$ 应用广义中值定理（或对插值多项式构造辅助函数）
  可得存在 $\xi \in (a,b)$ 使 $f''(\xi) = 2 f[a, x_0, b]$，即所证等式。
-/

/-- 第 8 题命题：设 $a < b$，$f : \mathbb{R} \to \mathbb{R}$ 在 $[a,b]$ 上连续、
在 $(a,b)$ 上二阶可导（即 $f$ 在 $(a,b)$ 上可导且其导函数 `deriv f` 在 $(a,b)$ 上可导），
且 $f(a) = f(b) = 0$。则对任意 $x_0 \in (a,b)$，存在 $\xi \in (a,b)$ 使

$$f''(\xi) = \frac{2 f(x_0)}{(x_0 - a)(x_0 - b)}.$$

其中 $f''(\xi)$ 写成 `deriv (deriv f) ξ`；$\xi$ 严格落在开区间 $(a,b)$ 内。 -/
abbrev p8_stmt : Prop :=
  ∀ a b : ℝ, a < b → ∀ f : ℝ → ℝ,
    ContinuousOn f (Set.Icc a b) →
    DifferentiableOn ℝ f (Set.Ioo a b) →
    DifferentiableOn ℝ (deriv f) (Set.Ioo a b) →
    f a = 0 → f b = 0 →
    ∀ x0 ∈ Set.Ioo a b,
      ∃ ξ ∈ Set.Ioo a b, deriv (deriv f) ξ = 2 * f x0 / ((x0 - a) * (x0 - b))

end

end awesome_exams.ma101a.midterm.y2020_fall.p8
