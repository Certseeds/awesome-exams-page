module

public import awesome_exams.ma127.final.y2022_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p7

@[expose] public section

/-!
# MA127 2022 春 期末 第七题

题面：求区域
$D=\{(x,y,z)\mid \sqrt{x^2+y^2}\le z\le\sqrt{1-x^2-y^2}\}$ 的形心。

交线为 $x^2+y^2=1/2$。用柱坐标计算得体积
$M=2\pi\left(\frac13-\frac{1}{3\sqrt2}\right)$，
关于 $xy$ 平面的一阶矩 $M_{xy}=\pi/8$，
由旋转对称性 $\bar x=\bar y=0$，
$$\bar z=\frac{M_{xy}}{M}=\frac{3(2+\sqrt2)}{16}.$$
-/

/-- 第七题：区域 $D$ 的体积为正，形心为
$\left(0,0,\frac{3(2+\sqrt2)}{16}\right)$。 -/
abbrev p7_stmt : Prop :=
  0 < volume7 ∧
    centroid7 0 = 0 ∧
      centroid7 1 = 0 ∧
        centroid7 2 = 3 * (2 + Real.sqrt 2) / 16

end

end awesome_exams.ma127.final.y2022_spring.p7
