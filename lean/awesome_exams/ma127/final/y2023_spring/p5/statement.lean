module

public import awesome_exams.ma127.final.y2023_spring.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p5

@[expose] public section

/-!
# MA127 2023 春 期末 第五题

题面：若上半球
$D:\ x^{2}+y^{2}+z^{2}\le1,\ z\ge0$ 的密度函数为
$\delta(x,y,z)=z$，计算此上半球的质心。

独立计算：区域关于 $x=0$、$y=0$ 对称且密度与 $x,y$ 无关，
故 $\bar x=\bar y=0$。
用球坐标 $x=r\sin\varphi\cos\theta,\ y=r\sin\varphi\sin\theta,\ z=r\cos\varphi$
（$0\le r\le1,\ 0\le\varphi\le\pi/2,\ 0\le\theta\le2\pi$）：
$$M=\iiint_D z\,dV
=\int_0^{2\pi}\!\!\int_0^{\pi/2}\!\!\int_0^1
 (r\cos\varphi)\,r^2\sin\varphi\,dr\,d\varphi\,d\theta
=\frac{\pi}{4},$$
$$M_{xy}=\iiint_D z^2\,dV
=\int_0^{2\pi}\!\!\int_0^{\pi/2}\!\!\int_0^1
 r^4\cos^2\varphi\sin\varphi\,dr\,d\varphi\,d\theta
=\frac{2\pi}{15}.$$
故 $\bar z=M_{xy}/M=\frac{8}{15}$，质心为 $(0,0,\frac{8}{15})$。
-/

/-- 第五题：上半球质量为正，质心为 $(0,0,\frac{8}{15})$。 -/
abbrev p5_stmt : Prop :=
  0 < mass5 ∧
    centroid5 0 = 0 ∧
      centroid5 1 = 0 ∧
        centroid5 2 = 8 / 15

end

end awesome_exams.ma127.final.y2023_spring.p5
