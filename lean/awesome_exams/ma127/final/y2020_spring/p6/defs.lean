module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p6

@[expose] public section

/-!
# MA127 2020 春 期末 第 6 题的给定对象

原题面：求幂级数
$\sum_{n=0}^{\infty}\dfrac{2^n}{\ln(n+2)}x^n$
的收敛区间。

形式化口径：实数 $x$ 属于收敛区间等价于级数
`∑ n, seriesTerm6 x n` 按通常部分和意义收敛，即使用
`SummationFilter.conditional ℕ`（实数级数的无条件可和 `Summable` 等价于绝对收敛，
不能用来判定左端点的条件收敛）。
-/

/-- 幂级数第 $n$ 项 $\dfrac{2^n}{\ln(n+2)}x^n$。 -/
noncomputable def seriesTerm6 (x : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n / Real.log ((n : ℝ) + 2) * x ^ n

/-- 级数 $\sum_{n\ge0}\frac{2^n}{\ln(n+2)}x^n$ 按通常部分和意义收敛。 -/
noncomputable def convergesAt6 (x : ℝ) : Prop :=
  Summable (fun n : ℕ => seriesTerm6 x n) (SummationFilter.conditional ℕ)

end

end awesome_exams.ma127.final.y2020_spring.p6
