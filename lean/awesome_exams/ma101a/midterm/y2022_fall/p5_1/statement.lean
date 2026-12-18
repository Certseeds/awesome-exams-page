module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2022_fall.p5_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2022 秋 期中 第 5-1 题（判断题）

原题面：设数列 $\{b_n\}$ 的每项都不为 $0$，且 $\lim_{n\to\infty}b_n=b\ne0$。
令 $a_n=\frac{\alpha b_{n+2}+\beta b_{n+1}}{b_n}$，其中 $\alpha,\beta$ 是常数，
则数列 $\{a_n\}$ 收敛。

该判断为**真**：分子 $=\alpha b_{n+2}+\beta b_{n+1}\to(\alpha+\beta)b$，
分母 $b_n\to b\ne0$，故 $a_n\to\alpha+\beta$。

形式化约定：
- `b : ℕ → ℝ`，`α β b0 : ℝ`；
- “每项不为 0” `∀ n : ℕ, b n ≠ 0`；“$b_n\to b_0$” `Tendsto b atTop (𝓝 b0)`；
  “$b\ne0$” `b0 ≠ 0`；
- `a_n` 写成 `(α * b (n + 2) + β * b (n + 1)) / b n`；
- 结论 “收敛” 写成 `∃ L : ℝ, Tendsto (fun n : ℕ => ...) atTop (𝓝 L)`；
  事实上 $L=\alpha+\beta$，但题面只要求收敛性，故存在形式更直接；docstring 说明。
-/

/-- 第 5-1 题（判断题，答案“对”）：若 $b_n\to b_0\ne0$ 且每项非零，则
$a_n=(\alpha b_{n+2}+\beta b_{n+1})/b_n$ 收敛。 -/
abbrev p5_1_stmt : Prop :=
  ∀ (b : ℕ → ℝ) (α β b0 : ℝ),
    (∀ n : ℕ, b n ≠ 0) → b0 ≠ 0 → Tendsto b atTop (𝓝 b0) →
    ∃ L : ℝ,
      Tendsto (fun n : ℕ => (α * b (n + 2) + β * b (n + 1)) / b n) atTop (𝓝 L)

end

end awesome_exams.ma101a.midterm.y2022_fall.p5_1
