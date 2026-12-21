module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p7

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）7 的给定对象

函数 $f(x)=\dfrac{1}{(1+x)^3}$ 及其 Maclaurin 级数的系数与通项。

由广义二项式展开，
$$\frac1{(1+x)^3}=\sum_{n=0}^{\infty}(-1)^n\binom{n+2}{2}x^n
=\sum_{n=0}^{\infty}(-1)^n\frac{(n+1)(n+2)}{2}x^n,
\qquad |x|<1.$$
-/

/-- Maclaurin 级数的系数
$c_n=(-1)^n\dfrac{(n+1)(n+2)}{2}$。 -/
noncomputable def maclaurinCoeff7 (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * ((((n : ℝ) + 1) * ((n : ℝ) + 2)) / 2)

/-- 幂级数的通项 $c_n x^n$。 -/
noncomputable def powerSeriesTerm7 (x : ℝ) (n : ℕ) : ℝ :=
  maclaurinCoeff7 n * x ^ n

end

end awesome_exams.ma127.final.y2020_spring_2.p7
