module

public import awesome_exams.ma127.final.y2020_spring.p11.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p11

open MeasureTheory

@[expose] public section

/-!
# MA127 2020 春 期末 第 11 题

原题面：用斯托克斯定理计算场
$\mathbf F=y\,\mathbf i+xz\,\mathbf j+x^2\,\mathbf k$
沿曲线 $C$ 的环流量，其中 $C$ 是平面 $x+y+z=1$ 在第一卦限截出的
三角形的边界，从上方看为逆时针方向。

答案：$-\dfrac56$。

计算：旋度
$$\nabla\times\mathbf F
=\begin{vmatrix}
\mathbf i&\mathbf j&\mathbf k\\
\partial_x&\partial_y&\partial_z\\
y&xz&x^2
\end{vmatrix}
=(-x)\,\mathbf i+(-2x)\,\mathbf j+(z-1)\,\mathbf k.$$
取朝上单位法向量 $(1,1,1)/\sqrt3$，在平面 $z=1-x-y$ 上
$$(\nabla\times\mathbf F)\cdot(1,1,1)\,dx\,dy
=(-3x+z-1)\,dx\,dy=(-4x-y)\,dx\,dy,$$
三角形区域 $0\le x\le1,\ 0\le y\le1-x$，故
$$\int_0^1\int_0^{1-x}(-4x-y)\,dy\,dx
=-\frac56.$$
另一方面直接沿三段边界计算环流量同样得
$-\frac12+0-\frac13=-\frac56$。

命题断言环流量为 $-\frac56$，且与旋度在三角形曲面上的通量相等
（斯托克斯定理）。
-/

/-- 第 11 题：场 $\mathbf F$ 沿三角形边界逆时针方向的环流量为 $-\frac56$，
且等于旋度在朝上三角形曲面上的通量（斯托克斯定理）。 -/
abbrev p11_stmt : Prop :=
  circulation11 = -(5 / 6 : ℝ) ∧ surfaceFlux11 = -(5 / 6 : ℝ)

end

end awesome_exams.ma127.final.y2020_spring.p11
