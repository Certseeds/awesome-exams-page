module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 选择题 1-2 的给定概念

题面：$F(x,y)$ 为二维随机变量 $(X,Y)$ 的分布函数，选出错误的结论：
(A) $F(+\infty,+\infty)=1$，
(B) $F(-\infty,-\infty)=0$，
(C) $F(+\infty,y)=1$，
(D) $F(x,-\infty)=0$。

正确选项（错误结论）为 (C)。对任意分布函数，
$F(+\infty,y)=\lim_{x\to+\infty}F(x,y)=F_Y(y)$，一般不等于 $1$。
例如取 $(X,Y)$ 恒为 $(0,0)$（退化分布 $\delta_{(0,0)}$），
则当 $y=-1$ 时 $F(x,-1)=P(X\le x,\ Y\le-1)=0$，
其 $x\to+\infty$ 的极限为 $0\ne1$。
-/

/-- 联合分布函数 $F(x,y)=P(X\le x,\ Y\le y)$。 -/
noncomputable def cdf12 (μ : Measure (ℝ × ℝ)) (x y : ℝ) : ℝ :=
  μ.real {p : ℝ × ℝ | p.1 ≤ x ∧ p.2 ≤ y}

/-- 退化在 $(0,0)$ 点的概率测度 $\delta_{(0,0)}$。 -/
noncomputable def delta00_12 : Measure (ℝ × ℝ) :=
  Measure.dirac ((0 : ℝ), (0 : ℝ))

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_2
