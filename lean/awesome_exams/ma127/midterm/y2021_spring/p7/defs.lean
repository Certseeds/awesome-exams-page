module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p7

@[expose] public section

/-!
# MA127 2021 春 期中 第七题（幂级数的收敛区间与和函数）的给定对象

题面幂级数
$$f(x)=\sum_{n=1}^{\infty}\frac{n+2}{n(n+1)}x^n.$$
通项从 $n=1$ 起；为统一起见从 `n : ℕ`（$n\ge0$）求和，而 $n=0$ 时
系数 $\frac{2}{0\cdot1}=0$（Lean 中除以 $0$ 为 $0$），故补上的 $n=0$
项为 $0$，不改变级数和。
在收敛区间 $|x|<1$ 内，
$$f(x)=1+\ln(1-x)\left(\frac1x-2\right)\quad(x\ne0),\qquad f(0)=0.$$
-/

/-- 第 7 题幂级数的通项
$\dfrac{n+2}{n(n+1)}x^n$（从 $n=0$ 起，$n=0$ 项为 $0$）。 -/
noncomputable def term7 (x : ℝ) (n : ℕ) : ℝ :=
  (((n : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 1))) * x ^ n

/-- 第 7 题幂级数在 $|x|<1$ 上的和函数
$1+\ln(1-x)(1/x-2)$（$x\ne0$），并规定 $f(0)=0$。 -/
noncomputable def f7sum (x : ℝ) : ℝ :=
  if x = 0 then 0 else 1 + Real.log (1 - x) * (1 / x - 2)

end

end awesome_exams.ma127.midterm.y2021_spring.p7
