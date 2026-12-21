module

public import awesome_exams.ma127.final.y2020_spring_2.p10.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p10

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）10（解答题）

原题面：用 Stokes 定理计算曲面积分
$\iint_S(\nabla\times F)\cdot n\,d\sigma$，其中
$F=xz\,i+yz\,j+xy\,k$，$S$ 是球面 $x^2+y^2+z^2=4$ 位于柱面
$x^2+y^2=1$ 内部且在 $xy$ 平面上方的部分（边界从上方看逆时针）。

计算：$\nabla\times F=(x-y,\ x-y,\ 0)$。$\partial S$ 为圆周
$x^2+y^2=1,\ z=\sqrt3$，按从上方看逆时针定向。由 Stokes 定理
$$\iint_S(\nabla\times F)\cdot n\,d\sigma
=\oint_{\partial S}F\cdot dr.$$
取 $(\cos t,\sin t,\sqrt3)$，$0\le t\le2\pi$，则
$$F\cdot r'(t)=\sqrt3\sin t\cos t-\sqrt3\cos t\sin t=0,$$
故积分为 $0$。（亦可直接计算曲面积分：$\nabla\times F$ 与上侧法向量的
点积关于 $x,y$ 反对称，在圆盘 $x^2+y^2\le1$ 上积分为 $0$。）

本命题断言该曲面积分为 $0$。
-/

/-- 第 10 题：该曲面积分为 $0$。 -/
abbrev p10_stmt : Prop :=
  surfaceIntegral10 = 0

end

end awesome_exams.ma127.final.y2020_spring_2.p10
