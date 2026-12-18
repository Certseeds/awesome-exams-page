module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2022_fall.p2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2022 秋 期中 第 2 题（证明题：用 ε-δ 定义证明左极限）

原题面：使用函数极限的 $\varepsilon-\delta$ 定义证明
$$\lim_{x \to 1^-} \frac{[4x]}{1+x} = \frac{3}{2},$$
其中 $[4x]$ 为取整函数（向下取整，即 floor）。

该极限为**真**：当 $x \to 1^-$（即 $x$ 从左侧充分接近 $1$，特别地 $x \in (3/4, 1)$）时，
$4x \in (3, 4)$，故 $\lfloor 4x \rfloor = 3$，于是
$\frac{\lfloor 4x \rfloor}{1+x} = \frac{3}{1+x} \to \frac{3}{2}$。

形式化约定：
- 「使用 $\varepsilon-\delta$ 定义证明」是题目的**证明方法要求**，不是极限结论本身的一部分；
  本命题只陈述极限结论。在 Mathlib 中 `Tendsto f (𝓝[<] 1) (𝓝 (3 / 2))` 就是
  $\lim_{x \to 1^-} f(x) = \frac{3}{2}$ 的滤子形式，它与 $\varepsilon-\delta$ 定义等价
  （`Metric.tendsto_nhdsWithin_nhds` / `Metric.tendsto_nhds_nhds` 等刻画），
  因此形式化命题忠实表达原题结论。证明时可展开 `Tendsto` 与 `𝓝[<]`，按 $\varepsilon-\delta$
  的方式选取 $\delta$。
- 左侧极限用 `𝓝[<] (1 : ℝ)` 表示，即 `nhdsWithin 1 (Set.Iio 1)`（$x < 1$ 且 $x \to 1$），
  对应 $x \to 1^-$。**不能**写成双边邻域 `𝓝 1`：函数在 $x \to 1^+$ 时
  $\lfloor 4x \rfloor = 4$，右极限为 $4/2 = 2 \ne 3/2$，故双边极限不存在。
- 取整函数 $[4x]$ 形式化为 `Int.floor (4 * x)`（即 Mathlib 的 `⌊4 * x⌋`，向下取整），
  其结果是整数 `ℤ`，再通过 `((Int.floor (4 * x) : ℤ) : ℝ)` 强制转换为实数 `ℝ`
  后参与实数除法。不能漏掉 `Int.floor` 或到 `ℝ` 的 cast。
- 分母为 `1 + x`；在 $x$ 接近 $1$ 的邻域内 $1 + x \ne 0$，故分式在 `𝓝[<] 1` 上良定义
  （Lean 中实数除法在分母为 `0` 时约定取 `0`，但此处分母不为零，无影响）。
- 分式的实数是 `((Int.floor (4 * x) : ℤ) : ℝ) / (1 + x)`；右侧极限值是 `3 / 2 : ℝ`。
-/

/-- 第 2 题命题：
$$\lim_{x \to 1^-} \frac{[4x]}{1+x} = \frac{3}{2}.$$

即函数 $f(x) = \frac{\lfloor 4x \rfloor}{1+x}$ 沿左侧邻域滤子 `𝓝[<] 1`
（$x \to 1^-$）趋于 `3 / 2`，写成
`Tendsto (fun x : ℝ => ((Int.floor (4 * x) : ℤ) : ℝ) / (1 + x)) (𝓝[<] (1 : ℝ)) (𝓝 (3 / 2 : ℝ))`。

其中 `Int.floor (4 * x)` 是向下取整函数 $\lfloor 4x \rfloor$（题面记号 $[4x]$），
整数值经 `((· : ℤ) : ℝ)` 转换为实数；`𝓝[<] (1 : ℝ)` 是左邻域滤子，表示 $x \to 1^-$。
极限值为 `3 / 2 : ℝ`。 -/
abbrev p2_stmt : Prop :=
  Tendsto (fun x : ℝ => ((Int.floor (4 * x) : ℤ) : ℝ) / (1 + x))
    (𝓝[<] (1 : ℝ)) (𝓝 (3 / 2 : ℝ))

end

end awesome_exams.ma101a.midterm.y2022_fall.p2
