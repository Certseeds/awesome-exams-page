module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p4

@[expose] public section

/-!
# MA127 2019 春 期末 第 4 题（幂级数）的给定对象

题面幂级数
$$\sum_{n=2}^{\infty}
  \frac{(-1)^n(x-1)^{2n+1}}{\sqrt{n+9012}\,\ln n}.$$
其中 $x$ 为实变元，$n\ge2$；通项记为 `term4 x n`。
-/

/-- 第 4 题幂级数的通项
$a_n(x)=\dfrac{(-1)^n(x-1)^{2n+1}}{\sqrt{n+9012}\ln n}$。 -/
noncomputable def term4 (x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (x - 1) ^ (2 * n + 1) /
    (Real.sqrt ((n : ℝ) + 9012) * Real.log (n : ℝ))

/-- 级数 $\sum_{n=2}^{\infty} a_n(x)$ 按通常部分和极限语义收敛
（条件收敛亦计入，见 `SummationFilter.conditional ℕ`）。 -/
noncomputable def series4 (x : ℝ) : Prop :=
  Summable (fun n : ℕ => term4 x (n + 2)) (SummationFilter.conditional ℕ)

/-- 级数 $\sum_{n=2}^{\infty} |a_n(x)|$ 绝对收敛（非负项，普通可和判定）。 -/
noncomputable def absSeries4 (x : ℝ) : Prop :=
  Summable (fun n : ℕ => |term4 x (n + 2)|)

end

end awesome_exams.ma127.final.y2019_spring.p4
