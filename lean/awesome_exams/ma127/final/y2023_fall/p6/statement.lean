module

public import awesome_exams.ma127.final.y2023_fall.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p6

@[expose] public section

/-!
# MA127 2023 秋 期末 第六题

题面：计算 $I=\iint_D x^2y^2\,dx\,dy$，
其中 $D$ 是由曲线 $x=\frac12$ 与 $y^2=2x$ 围成的平面区域。

独立核算：两曲线交于 $(1/2,1)$ 与 $(1/2,-1)$，
区域为 $0\le x\le1/2,\ -\sqrt{2x}\le y\le\sqrt{2x}$
（等价于 $-1\le y\le1,\ y^2/2\le x\le1/2$）。
先对 $y$ 积分：
$$\begin{aligned}
I&=\int_0^{1/2}x^2\left(\int_{-\sqrt{2x}}^{\sqrt{2x}}y^2\,dy\right)dx
 =\int_0^{1/2}x^2\cdot\frac23(2x)^{3/2}\,dx\\
&=\frac{2^{5/2}}{3}\int_0^{1/2}x^{7/2}\,dx
 =\frac{2^{5/2}}{3}\cdot\frac{1}{9/2}\left(\frac12\right)^{9/2}
 =\frac{2^{5/2}}{3}\cdot\frac29\cdot2^{-9/2}
 =\frac1{54}.
\end{aligned}$$
用另一积分次序检验：
$$\int_{-1}^{1}y^2\left(\int_{y^2/2}^{1/2}x^2\,dx\right)dy
 =\int_{-1}^{1}y^2\cdot\frac{1-y^6}{24}\,dy
 =\frac1{54}.$$
-/

/-- 第六题：该二重积分为 $\frac{1}{54}$。 -/
abbrev p6_stmt : Prop :=
  integral6 = 1 / 54

end

end awesome_exams.ma127.final.y2023_fall.p6
