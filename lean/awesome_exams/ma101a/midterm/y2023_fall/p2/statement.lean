module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2023_fall.p2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2023 秋 期中 第 2 题（证明题：用数列极限的 ε-N 定义证明极限）

原题面：使用数列极限的 $\varepsilon-N$ 定义证明:
$$\lim_{n\to\infty}\frac{4n^2+2n+5}{n^2-3n-1}=4.$$

该极限为**真**：分子分母同除以 $n^2$ 后，$\frac{4+2/n+5/n^2}{1-3/n-1/n^2}\to 4$。

形式化约定：
- 「使用数列极限的 $\varepsilon-N$ 定义证明」是题目的**证明方法要求**，不是极限
  结论本身的一部分；本命题只陈述极限结论。在 Mathlib 中
  `Tendsto f atTop (𝓝 4)` 就是 $\lim_{n\to\infty} f(n) = 4$ 的滤子形式，它与
  $\varepsilon-N$ 定义等价（`Metric.tendsto_atTop` 等刻画），因此形式化命题忠实
  表达原题结论；证明时可展开 `Tendsto` 与 `atTop`，按 $\varepsilon-N$ 的方式取 $N$。
- 题面 $n\to\infty$ 中的 $n$ 是数列下标，取 `n : ℕ`，公式中通过 `(n : ℝ)` 转为实数
  参与实数运算；**不能**误写成实变量 $x\to+\infty$，也不能漏掉 `atTop`。
- 分母 $n^2-3n-1$ 在 $n$ 充分大（$n\ge 4$）时为正且非零；Lean 中实数除法在分母为
  $0$ 时约定取 $0$，但 $n=0,1$ 等有限个初值的取值不影响 `atTop` 下的极限。
- 极限值为 `4`（实数）。
-/

/-- 第 2 题命题：
$$\lim_{n\to\infty}\frac{4n^2+2n+5}{n^2-3n-1}=4.$$

即数列 $f(n)=\frac{4n^2+2n+5}{n^2-3n-1}$（$n:\mathbb{N}$ 经 `(n : ℝ)` 转为实数后
计算）在 `atTop` 滤子（$n\to\infty$）下趋于 `4`；「用 $\varepsilon-N$ 定义证明」是
证明方法要求，`Tendsto ... atTop (𝓝 4)` 与 $\varepsilon-N$ 定义等价。分母
$n^2-3n-1$ 最终正/非零，$n=0,1$ 等初值不影响极限。 -/
abbrev p2_stmt : Prop :=
  Tendsto
    (fun n : ℕ => (4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 5) / ((n : ℝ) ^ 2 - 3 * (n : ℝ) - 1))
    atTop (𝓝 4)

end

end awesome_exams.ma101a.midterm.y2023_fall.p2
