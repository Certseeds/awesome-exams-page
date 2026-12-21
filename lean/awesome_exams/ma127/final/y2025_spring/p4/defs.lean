module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p4

@[expose] public section

/-!
# MA127 2025 春 期末 第四题的给定对象

题面判断两个数项级数的收敛类型：
1. $\displaystyle\sum_{n=1}^{\infty}\frac{(-1)^n n^3}{2^n}$；
2. $\displaystyle\sum_{n=2}^{\infty}(-1)^{n+1}\frac{1}{n\ln n}$。

这里把级数按自然数下标 `n = 0,1,...` 重排，`term41 n` 对应原下标 $n+1$，
`term42 n` 对应原下标 $n+2$。
使用 `SummationFilter.conditional ℕ` 表示按自然顺序部分和收敛
（实数列的无条件 `Summable` 等价于绝对收敛，不能刻画条件收敛）。
-/

/-- 级数 (1) 的第 `n+1` 项（原下标 $n+1$）：
$\dfrac{(-1)^{n+1}(n+1)^3}{2^{n+1}}$。 -/
noncomputable def term41 (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) ^ 3 / (2 : ℝ) ^ (n + 1)

/-- 级数 (2) 的第 `n+2` 项（原下标 $n+2$）：
$\dfrac{(-1)^{(n+2)+1}}{(n+2)\ln(n+2)}$。 -/
noncomputable def term42 (n : ℕ) : ℝ :=
  let m : ℕ := n + 2
  (-1 : ℝ) ^ (m + 1) / ((m : ℝ) * Real.log (m : ℝ))

/-- 实级数按自然顺序部分和收敛。 -/
noncomputable def Converges4 (f : ℕ → ℝ) : Prop :=
  Summable f (SummationFilter.conditional ℕ)

/-- 实级数绝对收敛：本身收敛且绝对值级数收敛。 -/
noncomputable def AbsolutelyConverges4 (f : ℕ → ℝ) : Prop :=
  Converges4 f ∧
    Summable (fun n : ℕ => |f n|) (SummationFilter.conditional ℕ)

/-- 实级数条件收敛：本身收敛但绝对值级数不收敛。 -/
noncomputable def ConditionallyConverges4 (f : ℕ → ℝ) : Prop :=
  Converges4 f ∧
    ¬ Summable (fun n : ℕ => |f n|) (SummationFilter.conditional ℕ)

end

end awesome_exams.ma127.final.y2025_spring.p4
