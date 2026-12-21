module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p4

@[expose] public section

/-!
# MA127 2023 春 期末 第四题的给定对象

题面考察级数
$$\sum_{n=2}^{\infty}
\frac{(-1)^{n}(x-1)^{2n+1}}{(n+2023)\ln n}.$$
这里用 `SummationFilter.conditional ℕ` 表示按自然顺序部分和收敛
（实数列的无条件 `Summable` 等价于绝对收敛，无法刻画端点处的条件收敛）。
-/

/-- 级数第 $n+2$ 项（对应原级数下标 $2,3,\dots$）：
$\dfrac{(-1)^{n+2}(x-1)^{2(n+2)+1}}{((n+2)+2023)\ln(n+2)}$。 -/
noncomputable def term4 (x : ℝ) (n : ℕ) : ℝ :=
  let m : ℕ := n + 2
  (-1 : ℝ) ^ m * (x - 1) ^ (2 * m + 1) /
    (((m : ℝ) + 2023) * Real.log (m : ℝ))

/-- 级数在 $x$ 处按通常部分和意义收敛。 -/
noncomputable def convergesAt4 (x : ℝ) : Prop :=
  Summable (fun n : ℕ => term4 x n) (SummationFilter.conditional ℕ)

/-- 级数在 $x$ 处绝对收敛。 -/
noncomputable def absolutelyConvergesAt4 (x : ℝ) : Prop :=
  Summable (fun n : ℕ => |term4 x n|) (SummationFilter.conditional ℕ)

/-- 级数在 $x$ 处条件收敛（收敛但不绝对收敛）。 -/
noncomputable def conditionallyConvergesAt4 (x : ℝ) : Prop :=
  convergesAt4 x ∧ ¬ absolutelyConvergesAt4 x

end

end awesome_exams.ma127.final.y2023_spring.p4
