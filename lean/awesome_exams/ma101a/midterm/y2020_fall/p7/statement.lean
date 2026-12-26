module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p7

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 7 题（导数绝对值受 $1/x^2$ 控制推出无穷远处极限存在）

原题面：设 $f(x)$ 在 $(0,+\infty)$ 上可导，且对于任意 $x \in (0,+\infty)$，
$|f^{\prime}(x)| < \frac{1}{x^{2}}$。证明：$\lim\limits_{x \rightarrow +\infty} f(x)$ 存在。

形式化约定：
- 函数取 `f : ℝ → ℝ`（定义在全体实数上；题设只对 $x>0$ 施加条件）；
- 定义域 $(0,+\infty)$ 写成 `Set.Ioi 0`（严格大于 $0$ 的实数，不含 $0$）；
  不使用 `Set.Ici 0`（会误含 $0$）或 `Set.Ioo 0 1`（会误加上界 $1$）；
- “$f(x)$ 在 $(0,+\infty)$ 上可导”写成 `DifferentiableOn ℝ f (Set.Ioi 0)`：
  即对每个 $x \in (0,+\infty)$，$f$ 在 $x$ 处可导。
  由于 `Set.Ioi 0` 是开集，`DifferentiableOn ℝ f (Set.Ioi 0)` 与
  `∀ x : ℝ, 0 < x → DifferentiableAt ℝ f x` 等价；
  这里只要求 $f$ 在 $(0,+\infty)$ 上可导，不要求 $f$ 在 $0$、负半轴或
  整个 $\mathbb{R}$ 上可导，也不要求 $f$ 在 $0$ 处右连续；
- “对于任意 $x \in (0,+\infty), |f^{\prime}(x)| < \frac{1}{x^{2}}$” 写成
  `∀ x : ℝ, 0 < x → |deriv f x| < 1 / x ^ 2`：
  `deriv f x` 是 Mathlib 中的（全）导数 $f'(x)$；在 $x>0$ 处由可导性
  （`DifferentiableOn` 在开集 `Set.Ioi 0` 上给出 `DifferentiableAt`）保证
  `deriv f x` 与通常的 $f'(x)$ 一致。不等式为严格小于 `<`（非 $\le$），
  右端为 $1/x^{2}$（$x>0$ 时为正）；前提 `0 < x` 不可省略，否则在 $x \le 0$
  处 $1/x^2$ 无意义或导数不受题设约束；
- 结论 “$\lim\limits_{x \rightarrow +\infty} f(x)$ 存在” 写成
  `∃ L : ℝ, Tendsto f atTop (𝓝 L)`：
  `atTop` 在 $\mathbb{R}$ 上表示 $x \to +\infty$，
  `Tendsto f atTop (𝓝 L)` 表示 $f(x) \to L$。“存在” 按数学分析通常含义指
  存在有限实数极限 $L$；这不是柯西条件、有界性
  或存在收敛子列等弱化结论。
- 命题为真：在 `solution.lean` 中采用初等中值定理证明，
  分别考察辅助函数 $g_{\pm}(t) = f(t) \pm t^{-1}$：
  由 $|f'(t)| < t^{-2}$ 可知 $g_+$ 在 $(0, +\infty)$ 上严格递减、
  $g_-$ 严格递增，由此结合 $|f(y) - f(x)| \le |x^{-1} - y^{-1}|$
  证得 $f(x)$ 在 $x \to +\infty$ 时满足柯西准则，
  由 $\mathbb{R}$ 的完备性知有限极限存在。
-/

/-- 第 7 题命题：若 `f : ℝ → ℝ` 在 $(0,+\infty)$ 上可导，且对任意 $x>0$ 有
$|f'(x)| < 1/x^2$，则 $f$ 在 $x \to +\infty$ 时存在有限极限，即存在 `L : ℝ` 使
`Tendsto f atTop (𝓝 L)`。

量词顺序：对任意函数 `f : ℝ → ℝ`，若 `f` 在 `Set.Ioi 0` 上可导，
且对任意 `x>0` 有 `|deriv f x| < 1/x^2`，
则存在 `L : ℝ` 使 `f` 沿 `atTop`（$x \to +\infty$）趋于 `L`。 -/
abbrev p7_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    DifferentiableOn ℝ f (Set.Ioi 0) →
    (∀ x : ℝ, 0 < x → |deriv f x| < 1 / x ^ 2) →
      ∃ L : ℝ, Tendsto f atTop (𝓝 L)

end

end awesome_exams.ma101a.midterm.y2020_fall.p7
