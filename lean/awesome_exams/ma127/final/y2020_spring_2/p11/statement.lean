module

public import awesome_exams.ma127.final.y2020_spring_2.p11.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p11

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）11（解答题）

原题面：用散度定理求 $F=xy\,i+(y^2+e^{xz^2})\,j+\sin(xy)\,k$
穿过区域 $D$ 边界向外的通量；$D$ 由抛物柱面 $z=1-x^2$ 与平面
$z=0,\ y=0,\ y+z=2$ 围成。

计算：散度
$$\nabla\cdot F=\frac{\partial(xy)}{\partial x}
+\frac{\partial(y^2+e^{xz^2})}{\partial y}
+\frac{\partial(\sin(xy))}{\partial z}
=y+2y+0=3y.$$
区域
$$D=\{(x,y,z):-1\le x\le1,\ 0\le z\le1-x^2,\ 0\le y\le2-z\}.$$
三维散度积分为
$$\iiint_D 3y\,dV
=\int_{-1}^{1}\!\int_0^{1-x^2}\!\int_0^{2-z}3y\,dy\,dz\,dx
=\int_{-1}^{1}\frac{8-(1+x^2)^3}{2}\,dx
=\frac{184}{35}.$$
直接计算四片边界曲面的向外曲面积分通量之和：
- 底面 $z=0$：通量为 $0$（被积函数 $-\sin(xy)$ 关于 $x$ 奇对称）；
- 顶面 $z=1-x^2$：通量为 $\int_{-1}^1 x^2(1+x^2)^2\,dx=\frac{184}{105}$；
- 侧面 $y=0$ 与斜面 $y=2-z$ 之和：$e^{xz^2}$ 项抵消、$\sin(x(2-z))$ 项奇对称抵消，
  剩余 $\int_{-1}^1\frac{8-(1+x^2)^3}{3}\,dx=\frac{368}{105}$；
总向外通量 $\frac{184}{105}+\frac{368}{105}=\frac{184}{35}$，与散度定理结果一致。

本命题同时断言三维散度积分与四片边界曲面的向外通量之和均等于 $\frac{184}{35}$。
-/

/-- 第 11 题：散度在 $D$ 上的三维体积积分与 $F$ 穿过 $\partial D$ 的向外通量之和
均等于 $\frac{184}{35}$。 -/
abbrev p11_stmt : Prop :=
  (∫ p in region11, divF11 p) = 184 / 35 ∧ boundaryFlux11 = 184 / 35

end

end awesome_exams.ma127.final.y2020_spring_2.p11
