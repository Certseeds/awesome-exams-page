module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p7

@[expose] public section

/-!
# MA127 2025 春 期中 第七题的给定对象

题面级数
$$\sum_{n=1}^{\infty}\frac{(-1)^{n+1}2^nx^n}{\sqrt{n^2-n+1}}.$$
以 $n\mapsto n+1$ 平移（$n\ge0$）得通项 `term7 x n`
$=\dfrac{(-1)^n(2x)^{n+1}}{\sqrt{n^2+n+1}}$。

本题无答案文件，结论为主代理演算核定：
收敛半径 $R=\frac12$，收敛域 $(-\frac12,\frac12]$；
$|x|<\frac12$ 时绝对收敛，$x=\frac12$ 时条件收敛，
$x=-\frac12$ 时发散。
-/

/-- 第 7 题幂级数的通项（下标平移后）
$a_n(x)=\dfrac{(-1)^n(2x)^{n+1}}{\sqrt{n^2+n+1}}$。 -/
noncomputable def term7 (x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (2 * x) ^ (n + 1) /
    Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1)

end

end awesome_exams.ma127.midterm.y2025_spring.p7
