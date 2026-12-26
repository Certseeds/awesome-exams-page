module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p4

@[expose] public section

/-!
# MA127 2019 春 期中 第四题（幂级数收敛半径与收敛区间）的给定对象

题面幂级数
$$\sum_{n=0}^{\infty}\frac{(-1)^{n+1}2^n x^n}{\sqrt{n^2+n+1}}.$$
通项记为 `term4 x n`（$n\ge0$），
收敛谓词 `series4 x` 按通常部分和极限语义用
`SummationFilter.conditional ℕ`，绝对收敛谓词 `absSeries4 x`
用绝对值的普通 `Summable`。
-/

/-- 第 4 题幂级数通项
$a_n(x)=\dfrac{(-1)^{n+1}2^n x^n}{\sqrt{n^2+n+1}}$。 -/
noncomputable def term4 (x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * x ^ n /
    Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1)

/-- 级数 $\sum_{n=0}^{\infty}term4\,x\,n$ 按通常部分和语义收敛。 -/
noncomputable def series4 (x : ℝ) : Prop :=
  Summable (fun n : ℕ => term4 x n) (SummationFilter.conditional ℕ)

/-- 级数 $\sum_{n=0}^{\infty}|term4\,x\,n|$ 绝对收敛。 -/
noncomputable def absSeries4 (x : ℝ) : Prop :=
  Summable (fun n : ℕ => |term4 x n|)

end

end awesome_exams.ma127.midterm.y2019_spring.p4
