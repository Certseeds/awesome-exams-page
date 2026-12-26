module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p8

@[expose] public section

/-!
# MA127 2021 春 期中 第八题（含参交错级数的收敛性）的给定对象

题面级数
$$\sum_{n=2}^{\infty}\frac{(-1)^{n+1}}{n^p(\ln n)^2},\qquad p>0.$$
将指标平移为 $n+2$（`n : ℕ`），对应原级数 $n=2,3,\dots$；
原符号 $(-1)^{n+1}$ 在平移后为 $(-1)^{n+3}$。
因 $\ln(n+2)>0$（$n\ge0$），分母良定义。
-/

/-- 第 8 题级数的通项
$\dfrac{(-1)^{n+3}}{(n+2)^p(\ln(n+2))^2}$（指标平移后）。 -/
noncomputable def term8 (p : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 3) /
    (((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2)

end

end awesome_exams.ma127.midterm.y2021_spring.p8
