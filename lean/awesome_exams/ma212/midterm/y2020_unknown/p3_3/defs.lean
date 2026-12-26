module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_3

@[expose] public section

/-!
# MA212 2020 期中 解答题 3-3 的给定对象

题面：设随机变量 $X$ 的密度为
$$f(x)=\begin{cases}kx(1-x),&0<x<1,\\0,&\text{其它}.\end{cases}$$
(1) 求常数 $k$；(2) 求 $Y=-3X+3$ 的取值范围与密度函数。

答案：(1) 由归一化
$$\int_0^1 kx(1-x)\,dx=k\left(\frac12-\frac13\right)=\frac{k}{6}=1,$$
得 $k=6$。
(2) $X\in(0,1)$ 故 $Y=3(1-X)\in(0,3)$。反解 $x=1-y/3$，变换雅可比
$|dx/dy|=1/3$，于是当 $0<y<3$ 时
$$f_Y(y)=f_X(1-y/3)\cdot\frac13
=6\left(1-\frac y3\right)\frac y3\cdot\frac13
=\frac{2y(3-y)}9,$$
其它处为 $0$。

`fY33` 按变量变换公式 `fX33 6 (1 - y / 3) / 3` 定义，
命题中再断言其化简为 $2y(3-y)/9$。
-/

/-- $X$ 的密度函数 $f_X(x)=kx(1-x)$（$0<x<1$），其它为 $0$。 -/
noncomputable def fX33 (k x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then k * x * (1 - x) else 0

/-- 由变量变换 $Y=-3X+3$ 得到的密度 $f_Y(y)=f_X(1-y/3)/3$（$0<y<3$）。 -/
noncomputable def fY33 (y : ℝ) : ℝ :=
  if 0 < y ∧ y < 3 then fX33 6 (1 - y / 3) / 3 else 0

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_3
