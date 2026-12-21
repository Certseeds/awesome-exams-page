module

public import awesome_exams.ma127.final.y2025_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p7

open MeasureTheory

@[expose] public section

/-!
# MA127 2025 春 期末 第七题

题面：求向量场
$$F=\left(3xy^{2}+e^{y^{2}}\cos(y^{2}+z^{2})\right)\mathbf i
 +(6x^{2}y-yz^{2})\mathbf j
 +\left(z^{3}/3+\ln(x^{2}+y^{2})\right)\mathbf k$$
穿过区域
$\Omega=\left\{(x,y,z)\mid 0\le z\le1-(2x^{2}+y^{2})\right\}$
边界的向外通量。

独立核算：
1. 真实边界曲面积分：$\partial\Omega$ 由顶面 $z=1-2x^2-y^2$（外法向量元
$(4x,2y,1)\,dx\,dy$）与底面 $z=0$（外法向量元 $(0,0,-1)\,dx\,dy$）组成，
投影均为椭圆盘 $E=\{2x^2+y^2\le1\}$。由于 $\ln(x^2+y^2)$ 在 $E$ 上 $L^1$ 可积，
两片边界通量各自收敛，合并后 $\pm\ln(x^2+y^2)$ 抵消；奇函数项
$4xe^{y^2}\cos(y^2+(1-2x^2-y^2)^2)$ 在 $E$ 上积分为 $0$；余下多项式项作代换
$u=\sqrt2\,x,\ v=y$ 化为单位圆盘上的积分：
$$\frac1{\sqrt2}\iint_{u^2+v^2\le1}
  \left(12u^2v^2-2v^2(1-u^2-v^2)^2+\frac{(1-u^2-v^2)^3}{3}\right)du\,dv
 =\frac1{\sqrt2}\left(\frac\pi2-\frac\pi{12}+\frac\pi{12}\right)
 =\frac{\sqrt2\,\pi}{4}.$$
2. 散度体积分：$\nabla\cdot F=3y^2+(6x^2-z^2)+z^2=6x^2+3y^2$，
$$\iiint_\Omega(6x^2+3y^2)\,dV
 =\iint_{2x^2+y^2\le1}(6x^2+3y^2)(1-2x^2-y^2)\,dx\,dy
 =\frac3{\sqrt2}\cdot2\pi\int_0^1 r^3(1-r^2)\,dr
 =\frac{\sqrt2\,\pi}{4}.$$

参考答案说明：其最终结果 $\frac{\sqrt2}{4}\pi$ 经核算正确；
但中间有若干笔误：散度一行误写为 $(6x^3+3y^2)$（应为 $6x^2+3y^2$），
变换叙述混入无关的 $z=r\cos\varphi$，末尾还多出与本题无关的
$\nabla\cdot F=\langle0,-1,2\rangle$（该向量实为第八题中 $F$ 的旋度）。
-/

/-- 第七题：$F$ 通过 $\Omega$ 边界的真实外向通量与散度体积分均等于
$\frac{\sqrt2\,\pi}{4}$。 -/
abbrev p7_stmt : Prop :=
  boundaryFlux7 = Real.sqrt 2 * Real.pi / 4 ∧
    (∫ p in region7, divF7 p) = Real.sqrt 2 * Real.pi / 4

end

end awesome_exams.ma127.final.y2025_spring.p7
