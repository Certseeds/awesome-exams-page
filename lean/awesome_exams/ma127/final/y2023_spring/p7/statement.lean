module

public import awesome_exams.ma127.final.y2023_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p7

open MeasureTheory

@[expose] public section

/-!
# MA127 2023 春 期末 第七题

题面：向量场
$F(x,y,z)=(z+xy^{2})\mathbf i+(2y+y^{3})\mathbf j-4zy^{2}\mathbf k$
的定义域 $V$ 是夹在曲面
$S_1: z=(x^{2}+y^{2})^{2}-1$ 与
$S_2: z=4-4(x^{2}+y^{2})$ 之间的闭区域，
使用散度定理计算向量场通过 $V$ 的边界从内向外的通量。

独立计算：
$\nabla\cdot F=y^2+(2+3y^2)-4y^2=2$。
两曲面交线满足 $(x^2+y^2)^2-1=4-4(x^2+y^2)$，令 $r^2=x^2+y^2$ 得
$r^4+4r^2-5=0$，即 $r^2=1$，$z=0$。
在 $r^2\le1$ 上 $S_1\le S_2$，故 $V$ 在 $xy$ 平面投影为 $r\le1$。
由散度定理并用柱坐标：
$$\mathrm{Flux}=\iiint_V 2\,dV
=2\int_0^{2\pi}\!\!\int_0^1\!\!\int_{r^4-1}^{4-4r^2}
 r\,dz\,dr\,d\theta
=4\pi\int_0^1 r(5-4r^2-r^4)\,dr
=4\pi\left(\frac52-1-\frac16\right)
=\frac{16\pi}{3}.$$
同时直接计算上下两片边界的外向通量也分别得 $4\pi$ 与 $\frac{4\pi}{3}$，
之和同为 $\frac{16\pi}{3}$。
-/

/-- 第七题：$F$ 通过 $V$ 边界的真实外侧通量与散度体积分均等于 $\frac{16\pi}{3}$。 -/
abbrev p7_stmt : Prop :=
  boundaryFlux7 = 16 * Real.pi / 3 ∧ (∫ p in region7, divF7 p) = 16 * Real.pi / 3

end

end awesome_exams.ma127.final.y2023_spring.p7
