module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p6

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 6 题（证明题：由导函数右极限存在推出右导数存在）

原题面：设函数 $f$ 在 $[x_{0}, x_{0}+\delta]$ 上连续，在 $(x_{0}, x_{0}+\delta)$ 上可导，
且 $\lim\limits_{x \rightarrow x_{0}} f^{\prime}(x)$ 存在。证明：$f$ 在 $x_{0}$ 处有右导数，
且 $f_{+}^{\prime}(x_{0})=\lim\limits_{x \rightarrow x_{0}^{+}} f^{\prime}(x)$。

形式化约定：
- 函数取 `f : ℝ → ℝ`；`x0 δ : ℝ` 为任意实数且以 `0 < δ` 为前提（保证区间
  $[x_0, x_0+\delta]$ 非退化，且 $x_0$ 的右侧小邻域落在 $(x_0, x_0+\delta)$ 内）；
- “$f$ 在 $[x_0, x_0+\delta]$ 上连续”写成
  `ContinuousOn f (Set.Icc x0 (x0 + δ))`；
- “$f$ 在 $(x_0, x_0+\delta)$ 上可导”写成
  `DifferentiableOn ℝ f (Set.Ioo x0 (x0 + δ))`；
- 题设“$\lim_{x \rightarrow x_0} f^{\prime}(x)$ 存在”按右极限理解：$f$ 只保证在
  $(x_0, x_0+\delta)$ 上可导，故 $f'$ 在该区间上有定义，$x \to x_0$ 只能从右侧逼近。
  在 Mathlib 中 `deriv f` 是全局导数，在 $(x_0, x_0+\delta)$ 上与通常的 $f'$ 一致；
  右邻域滤子 `𝓝[>] x0` 即 `nhdsWithin x0 (Set.Ioi x0)`，表示 $x \to x_0^{+}$。
  于是该极限存在且等于 `L : ℝ` 写成
  `Tendsto (deriv f) (𝓝[>] x0) (𝓝 L)`；
- 题面条件“$\lim\limits_{x \rightarrow x_{0}} f^{\prime}(x)$ 存在”在下列命题中作为论证前提，
  而不是结论的一部分：命题对任意 `L`（若 `L` 是 $f'$ 在 $x_0$ 处的右极限）证明结论。由于极限唯一，
  这与“若存在极限 `L`，则结论对 `L` 成立”等价；
- 结论“$f$ 在 $x_0$ 处有右导数且 $f'_+(x_0) = \lim_{x \to x_0^+} f'(x)$”写成
  `HasDerivWithinAt f L (Set.Ici x0) x0`：它断言差商
  $\frac{f(x)-f(x_0)}{x-x_0}$ 沿 `𝓝[Set.Ici x0] x0`（即从 $x_0$ 右侧，$x \ge x_0$）
  趋于 `L`，因此同时表达了“右导数存在”与“右导数的值等于 `L`”。
  这里取 `Set.Ici x0`（即 $[x_0, +\infty)$）；因 $x_0$ 是该集合的聚点，
  `HasDerivWithinAt f L (Set.Ici x0) x0` 与用 `Set.Ioi x0` 定义的右导数一致。
  等价地，当右导数存在时 `derivWithin f (Set.Ici x0) x0 = L`；但 `derivWithin`
  在导数不存在时按约定取 `0`，故用 `HasDerivWithinAt` 才能同时保证存在性；
- 命题不添加 $f$ 在 $x_0$ 处的双侧连续（仅在闭区间 $[x_0, x_0+\delta]$ 上连续，即含右连续）、
  $f$ 在 $\mathbb{R}$ 上整体可导等多余前提，
  也不要求 $f$ 在 $[x_0, x_0+\delta]$ 之外有定义或有任何性质。
-/

/-- 第 6 题命题：对任意 `x0 δ : ℝ`（`0 < δ`）与 `f : ℝ → ℝ`，若 `f` 在
$[x_0, x_0+\delta]$ 上连续、在 $(x_0, x_0+\delta)$ 上可导，且 `f'` 在 $x_0$ 处的
右极限存在并等于 `L`（`Tendsto (deriv f) (𝓝[>] x0) (𝓝 L)`），则 `f` 在 `x_0`
处有右导数且其值等于该极限，即 `HasDerivWithinAt f L (Set.Ici x0) x0`。

量词顺序：对任意 `x0 δ`（`0 < δ`）与任意 `f`，在连续、可导、右极限存在三个前提下，
对任意极限值 `L`，若 `deriv f` 沿右邻域滤子趋于 `L`，则 `HasDerivWithinAt` 成立。
极限的右向性由 `𝓝[>] x0` 体现；右导数由 `Set.Ici x0` 上的 `HasDerivWithinAt` 体现。 -/
abbrev p6_stmt : Prop :=
  ∀ (x0 δ : ℝ), 0 < δ → ∀ f : ℝ → ℝ,
    ContinuousOn f (Set.Icc x0 (x0 + δ)) →
    DifferentiableOn ℝ f (Set.Ioo x0 (x0 + δ)) →
    ∀ L : ℝ, Tendsto (deriv f) (𝓝[>] x0) (𝓝 L) →
      HasDerivWithinAt f L (Set.Ici x0) x0

end

end awesome_exams.ma101a.midterm.y2020_fall.p6
