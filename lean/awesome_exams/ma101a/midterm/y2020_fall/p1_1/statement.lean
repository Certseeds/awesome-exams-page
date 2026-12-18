module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 1-1 题（判断题）

原题面：设函数 $f$ 在 $x = 0$ 处连续。若 $\lim_{x \to 0} \frac{f(x)}{x}$ 存在，
则 $f(0) = 0$。

该命题为**真**：对 $x \ne 0$ 有 $f(x) = x \cdot \frac{f(x)}{x}$；当 $x \to 0$
（沿去心邻域）时 $\frac{f(x)}{x} \to L$ 且 $x \to 0$，故 $f(x) \to 0 \cdot L = 0$；
又 $f$ 在 $0$ 处连续给出 $f(x) \to f(0)$，由极限唯一性得 $f(0) = 0$。

因此这里直接形式化原命题（而非其否定）。

形式化约定：
- $f$ 取 `f : ℝ → ℝ`，“$f$ 在 $x = 0$ 处连续” 写成 `ContinuousAt f 0`；
- “$\lim_{x \to 0} \frac{f(x)}{x}$ 存在” 写成存在有限实数 $L$
  使 `Tendsto (fun x : ℝ => f x / x) (𝓝[≠] 0) (𝓝 L)`。
  这里用去心邻域 `𝓝[≠] 0`，因为 $\frac{f(x)}{x}$ 在 $x = 0$ 处无定义
  （Lean 中实数除以 `0` 约定为 `0`，但在去心邻域上该点不影响极限）；
  “存在” 按数学分析的标准含义理解为有限实数极限。
-/

/-- 第 1-1 题（判断题，结论为真）：若函数 $f : \mathbb{R} \to \mathbb{R}$ 在
$x = 0$ 处连续，且 $\lim_{x \to 0} \frac{f(x)}{x}$ 存在（为有限实数），
则 $f(0) = 0$。 -/
abbrev p1_1_stmt : Prop :=
  ∀ f : ℝ → ℝ, ContinuousAt f 0 →
    (∃ L : ℝ, Tendsto (fun x : ℝ => f x / x) (𝓝[≠] 0) (𝓝 L)) → f 0 = 0

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_1
