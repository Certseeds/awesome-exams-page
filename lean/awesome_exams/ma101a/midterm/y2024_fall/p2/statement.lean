module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2024_fall.p2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2024 秋 期中 第 2 题（证明题：用 ε-δ 定义证明右极限）

原题面：用 $\varepsilon - \delta$ 定义证明：
$$\lim_{x \to 0^+} \sqrt{6x - x^2} = 0.$$

该极限为**真**：当 $x \to 0^+$ 时，$6x - x^2 = x(6 - x)$；对 $0 < x < 6$，
$6x - x^2 > 0$，且
$$0 \le \sqrt{6x - x^2} \le \sqrt{6x} \to 0,$$
故右极限为 $0$。

形式化约定：
- 「用 $\varepsilon-\delta$ 定义证明」是题目的**证明方法要求**，不是极限结论本身的一部分；
  本命题只陈述极限结论。在 Mathlib 中
  `Tendsto (fun x : ℝ => Real.sqrt (6 * x - x ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))`
  就是 $\lim_{x \to 0^+} \sqrt{6x - x^2} = 0$ 的滤子形式，它与 $\varepsilon-\delta$ 定义等价
  （`Metric.tendsto_nhdsWithin_nhds` 等刻画），因此形式化命题忠实表达原题结论；
  证明时可展开 `Tendsto` 与 `𝓝[>]`，按 $\varepsilon-\delta$ 的方式选取 $\delta$。
- 右极限用 `𝓝[>] (0 : ℝ)` 表示，即 `nhdsWithin 0 (Set.Ioi 0)`（$x > 0$ 且 $x \to 0$），
  对应 $x \to 0^+$。**不能**写成双边邻域 `𝓝 0`：原题函数
  $\sqrt{6x - x^2}$ 的实定义域为 $[0, 6]$，在 $x < 0$ 时根号内为负、在实数上无通常意义
  （Lean 的 `Real.sqrt` 约定负数取 $0$，若用 `𝓝 0` 会把定义域外的约定值混入，
  偏离题面的一侧极限）。
- 在 $x \to 0^+$ 的邻域内（具体地 $0 < x < 6$）有 $6x - x^2 \ge 0$，因此
  `Real.sqrt (6 * x - x ^ 2)` 在这些点上有通常实义。
- 根号内的被开方式直接编码为 `6 * x - x ^ 2`（对应题面 $6x - x^2$），
  右端极限值为 `0`（实数）。
-/

/-- 第 2 题命题：
$$\lim_{x \to 0^+} \sqrt{6x - x^2} = 0.$$

即函数 $f(x) = \sqrt{6x - x^2}$ 沿右邻域滤子 `𝓝[>] (0 : ℝ)`
（$x \to 0^+$）趋于 `0`，写成
`Tendsto (fun x : ℝ => Real.sqrt (6 * x - x ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))`。

其中 `Real.sqrt (6 * x - x ^ 2)` 是 $\sqrt{6x - x^2}$；`𝓝[>] (0 : ℝ)` 是右邻域滤子，
表示 $x \to 0^+$；在 $0 < x < 6$ 上 $6x - x^2 \ge 0$，`Real.sqrt` 有通常实义。
「用 $\varepsilon-\delta$ 定义证明」是证明方法要求。 -/
abbrev p2_stmt : Prop :=
  Tendsto (fun x : ℝ => Real.sqrt (6 * x - x ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))

end

end awesome_exams.ma101a.midterm.y2024_fall.p2
