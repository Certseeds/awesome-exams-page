module

public import awesome_exams.ma127.final.y2020_spring_2.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p4

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）4（解答题）

原题面：求极坐标曲线 $r=\sin^{3}(\theta/3)$，$0\le\theta\le\frac\pi4$
的长度。

计算：$r'(\theta)=\sin^{2}(\theta/3)\cos(\theta/3)$，故
$$r^2+(r')^2=\sin^4(\theta/3)(\sin^2+\cos^2)
=\sin^4(\theta/3),$$
在 $0\le\theta\le\frac\pi4$ 上 $\sin(\theta/3)\ge0$，被积函数为
$\sin^2(\theta/3)$。于是
$$L=\int_0^{\pi/4}\sin^2\frac\theta3\,d\theta
=3\int_0^{\pi/12}\sin^2 u\,du
=3\left(\frac{\pi}{24}-\frac18\right)
=\frac{\pi-3}{8}.$$

本命题断言弧长等于 $\frac{\pi-3}{8}$。
-/

/-- 第 4 题：极坐标曲线 $r=\sin^3(\theta/3)$ 在 $[0,\pi/4]$ 上的弧长
为 $\frac{\pi-3}{8}$。 -/
abbrev p4_stmt : Prop :=
  polarArcLength4 = (Real.pi - 3) / 8

end

end awesome_exams.ma127.final.y2020_spring_2.p4
