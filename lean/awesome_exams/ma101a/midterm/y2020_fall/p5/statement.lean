module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p5

open Filter

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 5 题（证明题：连续函数在无穷远处趋于正无穷时有最小值）

原题面：已知函数 $f$ 在 $\mathbb{R}$ 上连续，且
$\lim\limits_{x \rightarrow \infty} f(x)=+\infty$。
证明：$f$ 在 $\mathbb{R}$ 上有最小值。

形式化约定：
- 函数取 `f : ℝ → ℝ`；
- “$f$ 在 $\mathbb{R}$ 上连续”写成 `Continuous f`，即 `f` 在每一点连续；
- 题面极限记号是 $x \to \infty$（不是 $x \to +\infty$）。按数学分析惯例，
  $\lim_{x \to \infty} f(x) = +\infty$ 表示 $|x| \to \infty$ 时 $f(x) \to +\infty$，
  即正、负两端都趋于 $+\infty$。在 Mathlib 中写成
  `Tendsto f (Filter.cocompact ℝ) atTop`：
  `Filter.cocompact ℝ` 是补集为紧集（在 $\mathbb{R}$ 上即补集有界）的滤子，
  表示“对充分大的 $|x|$”（$x$ 落在任意紧集之外）；
  `atTop` 在 $\mathbb{R}$ 上表示趋于 $+\infty$。
  这与显式写法 `Tendsto f atTop atTop ∧ Tendsto f atBot atTop` 等价，
  而不只是 `Tendsto f atTop atTop`（后者只要求 $x \to +\infty$；反例 $f(x)=x$
  在 $x \to -\infty$ 时不趋于 $+\infty$，却满足单边条件，故单边写法会使命题变假）；
- “$f$ 在 $\mathbb{R}$ 上有最小值”写成 `∃ x0 : ℝ, ∀ x : ℝ, f x0 ≤ f x`：
  即存在 `x0 : ℝ`，使 `f x0` 被所有函数值 `f x` 控制（取得全局最小值），
  不是下确界，也不是局部极小；
- 命题为真：取 $M = f(0)$；由 $|x| \to \infty$ 时 $f(x) \to +\infty$，
  存在 $R$ 使 $|x| \ge R \Rightarrow f(x) > M$；在紧区间 $[-R, R]$ 上连续函数
  取到最小值；区间外 $f(x) > M \ge$ 区间内最小值，合并即得全局最小值。
  （Mathlib 中该命题由 `Continuous.exists_forall_le` 直接给出。）
-/

/-- 第 5 题命题：若函数 `f : ℝ → ℝ` 在 $\mathbb{R}$ 上连续，且
$\lim_{x \to \infty} f(x) = +\infty$（即 $|x| \to \infty$ 时 $f(x) \to +\infty$，
形式化为 `Tendsto f (Filter.cocompact ℝ) atTop`），
则 `f` 在 $\mathbb{R}$ 上有最小值：存在 `x0 : ℝ`，使对一切 `x : ℝ`
有 `f x0 ≤ f x`。 -/
abbrev p5_stmt : Prop :=
  ∀ f : ℝ → ℝ, Continuous f →
    Tendsto f (Filter.cocompact ℝ) atTop →
      ∃ x0 : ℝ, ∀ x : ℝ, f x0 ≤ f x

end

end awesome_exams.ma101a.midterm.y2020_fall.p5
