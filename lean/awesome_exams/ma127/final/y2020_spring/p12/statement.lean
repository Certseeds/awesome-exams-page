module

public import awesome_exams.ma127.final.y2020_spring.p12.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p12

@[expose] public section

/-!
# MA127 2020 春 期末 第 12 题

原题面：用散度定理求场
$\mathbf F=x^2\,\mathbf i+y^2\,\mathbf j+z^2\,\mathbf k$
穿过区域 $D$ 边界的向外通量，其中 $D$ 是实心圆柱
$x^2+y^2\le4$ 被平面 $z=0$ 与 $z=1$ 截出的区域。

答案：$4\pi$。

独立核算：
$$\nabla\cdot\mathbf F=2x+2y+2z.$$
用柱坐标 $x=r\cos\theta,\ y=r\sin\theta$，
$D$ 对应 $0\le\theta\le2\pi,\ 0\le r\le2,\ 0\le z\le1$，
体积元 $dV=r\,dz\,dr\,d\theta$。于是
$$\iiint_D 2(x+y+z)\,dV
=\int_0^{2\pi}\int_0^2\int_0^1 2(r\cos\theta+r\sin\theta+z)\,r\,dz\,dr\,d\theta
=4\pi.$$
其中 $\int_0^{2\pi}(\cos\theta+\sin\theta)\,d\theta=0$，
剩下
$\int_0^{2\pi}\int_0^2 r\,dr\,d\theta=2\pi\cdot2=4\pi$。

直接计算各部分边界通量也一致：
- 侧面：$\mathbf F\cdot(\partial_\theta\times\partial_z)
  =8\cos^3\theta+8\sin^3\theta$，在一周上积分为 $0$；
- 上底面 $z=1$：外法向量朝上，$\mathbf F\cdot(0,0,r)=r$，
  通量 $\int_0^2\int_0^{2\pi}r\,d\theta\,dr=4\pi$；
- 下底面 $z=0$：$F_z=0$，外法向量朝下，通量为 $0$。

因此总向外通量为 $4\pi$。

备注：答案文件首行三重积分的 $\theta$ 上限写作 $\pi$ 是笔误，
下一行已改为 $2\pi$，最终结果 $4\pi$ 与独立核算一致。
-/

/-- 第 12 题：散度在 $D$ 上的三重积分与 $\mathbf F$ 穿过 $D$ 边界的向外通量
均等于 $4\pi$。 -/
abbrev p12_stmt : Prop :=
  divergenceIntegral12 = 4 * Real.pi ∧ boundaryFlux12 = 4 * Real.pi

end

end awesome_exams.ma127.final.y2020_spring.p12
