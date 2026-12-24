module

public import awesome_exams.ma212.final.y2020_spring.p3_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p3_3

@[expose] public section

open MeasureTheory

/-!
# MA212 2020 春 期末 问答题 3-3

原题面：设 $(X,Y)$ 的概率密度为
$f(x,y)=\begin{cases}x^2+axy,&0\le x\le 1,\ 0\le y\le 2,\\0,&\text{其它}.\end{cases}$
试求：(1) $a$；(2) $P\{X+Y\ge1\}$；(3) $X$ 与 $Y$ 是否相互独立。

独立核算：

(1) 由归一化条件
$$
1=\int_0^1\int_0^2(x^2+axy)\,dy\,dx
=\int_0^1\left(2x^2+2ax\right)\,dx
=\frac23+a,
$$
故 $a=\frac13$。此时 $x^2+\frac13xy\ge0$ 在矩形 $[0,1]\times[0,2]$ 上成立，
故确为合法概率密度。

(2) 取 $a=\frac13$，事件 $\{X+Y\ge1\}$ 在矩形内对应
$0\le x\le1$、$1-x\le y\le2$。于是
$$
P\{X+Y\ge1\}
=\int_0^1\int_{1-x}^{2}\left(x^2+\frac13xy\right)\,dy\,dx
=\int_0^1\left(\frac x2+\frac43x^2+\frac56x^3\right)\,dx
=\frac{65}{72}.
$$

(3) 边缘密度分别为（对 $a=\frac13$）
$$
f_X(x)=2x^2+\frac23x\quad(0\le x\le1),
\qquad
f_Y(y)=\frac13+\frac y6\quad(0\le y\le2).
$$
例如在 $x=1,y=0$ 处，联合密度 $f(1,0)=1$，而
$f_X(1)f_Y(0)=\frac83\cdot\frac13=\frac89\ne1$，
故联合密度不等于边缘密度之积，$X$ 与 $Y$ 不相互独立。

形式化中，(3) 以联合测度不等于两个边缘测度的乘积测度表达不独立。

答案：(1) $a=\frac13$；(2) $P\{X+Y\ge1\}=\frac{65}{72}$；(3) 不相互独立。
-/

/-- 第 3-3(1) 题：使 `density33 a` 成为合法概率密度的参数唯一为 $a=1/3$。 -/
abbrev p3_3_1_stmt : Prop :=
  ∀ a : ℝ, ValidDensity33 a ↔ a = 1 / 3

/-- 第 3-3(2) 题：当 $a=1/3$ 时，$P\{X+Y\ge1\}=65/72$。 -/
abbrev p3_3_2_stmt : Prop :=
  (jointMeasure33 (1 / 3)).real eventSumGE33 = 65 / 72

/-- 第 3-3(3) 题：$X$ 与 $Y$ 不相互独立。 -/
abbrev p3_3_3_stmt : Prop :=
  ¬ independent33

/-- 第 3-3 题总命题：三个小问结论的合取。 -/
abbrev p3_3_stmt : Prop :=
  p3_3_1_stmt ∧ p3_3_2_stmt ∧ p3_3_3_stmt

end

end awesome_exams.ma212.final.y2020_spring.p3_3
