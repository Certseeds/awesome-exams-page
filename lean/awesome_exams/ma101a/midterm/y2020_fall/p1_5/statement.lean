module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_5

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 1-5 题（判断题）

原题面：若函数 $f$ 在区间 $I$ 上一致连续，且 $f$ 存在反函数 $f^{-1}$，
则 $f^{-1}$ 在其定义域上也一致连续。

该断言为**假**。反例：取区间 $I = [0, +\infty)$ 与函数 $f(x) = \frac{x}{1+x}$。
$f$ 在 $I$ 上一致连续（事实上对 $x \ge 0$ 有 $|f'(x)| = \frac{1}{(1+x)^2} \le 1$，
故 $f$ 在 $I$ 上 Lipschitz 连续），且 $f$ 在 $I$ 上严格单调从而单射；其反函数
$f^{-1} : [0, 1) \to [0, +\infty)$ 为 $f^{-1}(y) = \frac{y}{1-y}$。但 $f^{-1}$
在其定义域 $[0, 1)$ 上不一致连续：取 $y_n = 1 - \frac{1}{n}$、
$z_n = 1 - \frac{1}{2n}$（$n \ge 2$），则 $y_n, z_n \in [0, 1)$，
$|y_n - z_n| = \frac{1}{2n} \to 0$，而
$|f^{-1}(y_n) - f^{-1}(z_n)| = |(n-1) - (2n-1)| = n \to +\infty$。
因此原全称断言不成立；本命题形式化其否定（即存在反例）。

形式化约定：
- “$I$ 是区间” 写成 `Convex ℝ I`：实数集的凸子集恰为区间（含开、闭、半开、
  有界、无界区间）；
- “$f$ 在 $I$ 上一致连续” 写成 `UniformContinuousOn f I`（Mathlib 定义）；
- “$f$ 存在反函数 $f^{-1}$” 写成 `Set.InjOn f I`，即 $f$ 限制在 $I$ 上单射，
  从而 $f : I \to f(I)$ 是双射并存在反函数；
- “$f^{-1}$ 在其定义域上” 中反函数的定义域是 $f$ 在 $I$ 上的值域 `f '' I`
  （**不是**整个 `ℝ`）；“$f^{-1}$ 在其定义域上一致连续” 写成
  `UniformContinuousOn (Function.invFunOn f I) (f '' I)`。其中
  `Function.invFunOn f I` 把 $y \in f(I)$ 映到 $I$ 中满足 $f(x) = y$ 的唯一
  点 $x$（由 `Set.InjOn f I` 保证唯一）；它在 `f '' I` 之外如何取值不影响
  只考察定义域 `f '' I` 上点对的 `UniformContinuousOn`。
-/

/-- 第 1-5 题（判断题，答案“错”）：原全称断言

“对任意区间 $I \subseteq \mathbb{R}$ 与函数 $f : \mathbb{R} \to \mathbb{R}$，
若 $f$ 在 $I$ 上一致连续且 $f$ 存在反函数 $f^{-1}$，则 $f^{-1}$ 在其定义域上
也一致连续”

不成立；等价地，存在区间 `I` 与函数 `f`，使 `f` 在 `I` 上一致连续且 `f` 限制在
`I` 上单射（故反函数存在），但反函数 `Function.invFunOn f I` 在其定义域
`f '' I` 上不一致连续。反例可取 $I = [0, +\infty)$，$f(x) = \frac{x}{1+x}$。 -/
abbrev p1_5_stmt : Prop :=
  ¬ (∀ (I : Set ℝ) (f : ℝ → ℝ),
      Convex ℝ I →
        UniformContinuousOn f I →
          Set.InjOn f I →
            UniformContinuousOn (Function.invFunOn f I) (f '' I))

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_5
