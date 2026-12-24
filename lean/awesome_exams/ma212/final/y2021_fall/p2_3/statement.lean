module

public import awesome_exams.ma212.final.y2021_fall.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_3

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-3

原题面：若
$$f(x)=\begin{cases}Ax^2,&1\le x\le 2,\\ Ax,&2<x<3,\\ 0,&\text{其它}\end{cases}$$
为某随机变量的密度函数，则常数 $A=$ ______。

独立核算与答案：由 $\int_1^2 Ax^2\,dx=\frac{7A}{3}$ 与
$\int_2^3 Ax\,dx=\frac{5A}{2}$，得总积分
$\left(\frac73+\frac52\right)A=\frac{29}{6}A$。
令其等于 $1$ 得 $A=\frac{6}{29}$，且此时 $f_A\ge 0$，确为概率密度。
-/

/-- 2-3 题：在 $f_A\ge 0$ 条件下，$f_A$ 为概率密度当且仅当
$A=\frac{6}{29}$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ A : ℝ, (∀ x : ℝ, 0 ≤ density23 A x) →
    (IsProbabilityMeasure (density23Measure A) ↔ A = (6 : ℝ) / 29)

end

end awesome_exams.ma212.final.y2021_fall.p2_3
