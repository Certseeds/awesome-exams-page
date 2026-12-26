module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2024_fall.p2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2024 秋 期末 第 2 题（ε-N 语言证明数列极限）

原题面：用 $\varepsilon-N$ 语言证明
$\displaystyle \lim \limits_{n \to \infty} \frac{2n+4}{4n-5} = \frac12$。

形式化约定：

- 命题用 `Filter.Tendsto` 表达为
  `Tendsto (fun n : ℕ => (2 * (n : ℝ) + 4) / (4 * (n : ℝ) - 5)) atTop (𝓝 (1 / 2))`；
  其中 `n : ℕ` 并转换为 `ℝ` 参与运算。
- “用 $\varepsilon-N$ 语言证明”是对证明方法的要求，不改变所陈述的数学命题；
  解答中给出显式 $\varepsilon$-$N$ 估计。
- `4n - 5` 在 `ℕ` 上恒非零（仅 `n = 0, 1` 时为负），有限个初值不影响 `atTop` 极限。
-/

/-- 第 2 题：$\displaystyle \lim \limits_{n \to \infty}\frac{2n+4}{4n-5}=\frac12$。 -/
abbrev p2_stmt : Prop :=
  Tendsto (fun n : ℕ => (2 * (n : ℝ) + 4) / (4 * (n : ℝ) - 5)) atTop (𝓝 (1 / 2))

end

end awesome_exams.ma101a.final.y2024_fall.p2
