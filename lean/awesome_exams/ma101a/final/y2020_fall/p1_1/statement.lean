module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p1_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 1-1 题（判断题）

原题面：$f$ 在 $\mathbb{R}$ 上单调、有界，则
$\lim_{x\to+\infty}[f(x)-f(-x)]$ 存在。

该命题为**真**：单调函数在 $\mathbb{R}$ 上若上下有界，则 $x\to+\infty$ 与
$x\to-\infty$ 时的极限均存在（分别为单调有界定理的对应版本）；
$f(-x)$ 在 $x\to+\infty$ 时即 $f$ 在 $-\infty$ 方向的极限，故差也有极限。
单调递减情形由 $f$ 单调递增/递减分别处理（递减时相应极限亦存在）。

形式化约定：
- “单调”写为 `Monotone f ∨ Antitone f`；
- “有界”写为存在常数 $M$ 使 $|f(x)|\le M$ 对一切 $x$ 成立（上下均有界）；
- “极限存在”按数学分析含义理解为存在有限实数 $L$ 使
  `Tendsto (fun x => f x - f (-x)) atTop (𝓝 L)`。
-/

/-- 第 1-1 题（判断题，结论为真）：$\mathbb{R}$ 上单调有界函数 $f$ 满足
$f(x)-f(-x)$ 在 $x\to+\infty$ 时极限存在。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (f : ℝ → ℝ),
    (Monotone f ∨ Antitone f) →
    (∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M) →
    ∃ L : ℝ, Tendsto (fun x : ℝ => f x - f (-x)) atTop (𝓝 L)

end

end awesome_exams.ma101a.final.y2020_fall.p1_1
