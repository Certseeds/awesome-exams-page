module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p2_4

@[expose] public section

/-!
# MA127 2024 春 期中 填空题 2-4

原题面：$\displaystyle\sum_{n=1}^{\infty}\frac{1}{n\cdot2^n}
=\underline{\quad\quad\quad}$。

答案：$\ln2$。由
$\displaystyle\sum_{n=1}^{\infty}\frac{x^n}{n}=-\ln(1-x)$
（$|x|<1$），取 $x=\frac12$ 得
$$\sum_{n=1}^{\infty}\frac{1}{n2^n}=-\ln\frac12=\ln2.$$

形式化约定：命题用 `HasSum` 断言从 $n=1$ 起的级数
（以 `n+1` 移位写成 $n\ge0$）收敛到 `Real.log 2`。
-/

/-- 第 2-4 题：$\displaystyle\sum_{n=1}^{\infty}\frac{1}{n\cdot2^n}=\ln2$。 -/
abbrev p2_4_stmt : Prop :=
  HasSum
    (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n + 1)))
    (Real.log 2)

end

end awesome_exams.ma127.midterm.y2024_spring.p2_4
