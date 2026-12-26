module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p2

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）第二题的给定对象

题面幂级数
$$\sum_{n=1}^{\infty}(-1)^n\frac{x^n}{\sqrt{n^2+3}},$$
其中 $x$ 为实变元。通项从 $n=1$ 起，为忠实题面用指标平移 `n + 1`；
级数收敛按通常部分和极限语义 `SummationFilter.conditional ℕ` 表示，
绝对收敛为绝对值级数的无条件可和 `Summable`。
-/

/-- 第 2 题幂级数的通项（指标平移后）
$a_n(x)=\dfrac{(-1)^{n+1}x^{n+1}}{\sqrt{(n+1)^2+3}}$。 -/
noncomputable def term2 (x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) /
    Real.sqrt (((n : ℝ) + 1) ^ 2 + 3)

/-- 幂级数在 $x$ 处按部分和意义收敛（条件收敛亦计入）。 -/
noncomputable def series2 (x : ℝ) : Prop :=
  Summable (fun n : ℕ => term2 x n) (SummationFilter.conditional ℕ)

/-- 幂级数在 $x$ 处绝对收敛。 -/
noncomputable def absSeries2 (x : ℝ) : Prop :=
  Summable (fun n : ℕ => |term2 x n|)

end

end awesome_exams.ma127.midterm.y2018_spring_2.p2
