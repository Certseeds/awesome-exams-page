module

public import awesome_exams.ma127.final.y2025_spring.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p6

@[expose] public section

/-!
# MA127 2025 春 期末 第六题

题面：求区域
$D=\left\{(x,y,z)\mid x^2+y^2\le z\le1\right\}$ 的形心。

独立核算：区域关于 $x=0$ 与 $y=0$ 对称，故
$\bar x=\bar y=0$。用柱坐标 $x=r\cos\theta,\ y=r\sin\theta$，
$0\le r\le1$，$r^2\le z\le1$，$dV=r\,dz\,dr\,d\theta$：
$$M=\iiint_D 1\,dV
 =\int_0^{2\pi}\!\!\int_0^1\!\!\int_{r^2}^1 r\,dz\,dr\,d\theta
 =2\pi\int_0^1 r(1-r^2)\,dr=\frac{\pi}{2},$$
$$M_{xy}=\iiint_D z\,dV
 =\int_0^{2\pi}\!\!\int_0^1\!\!\int_{r^2}^1 z r\,dz\,dr\,d\theta
 =\pi\int_0^1 r(1-r^4)\,dr=\frac{\pi}{3}.$$
故 $\bar z=M_{xy}/M=\frac{2}{3}$，形心为 $(0,0,\frac23)$。

参考答案中间写作积分时把变量误写为 $t$ 等，但其质量 $\pi/2$、
一阶矩 $\pi/3$ 与最终形心 $(0,0,\frac23)$ 经独立核算正确。
-/

/-- 第六题：区域体积为正，形心为 $(0,0,\frac{2}{3})$。 -/
abbrev p6_stmt : Prop :=
  0 < mass6 ∧
    centroid6 0 = 0 ∧
      centroid6 1 = 0 ∧
        centroid6 2 = 2 / 3

end

end awesome_exams.ma127.final.y2025_spring.p6
