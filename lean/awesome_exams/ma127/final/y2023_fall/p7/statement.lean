module

public import awesome_exams.ma127.final.y2023_fall.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p7

@[expose] public section

/-!
# MA127 2023 秋 期末 第七题

题面：求由曲线 $r=\sin\theta$ 与 $r=\cos\theta$ 所围成区域的面积。

独立核算：两曲线交于 $r=0$（极点）及 $\theta=\pi/4,\ r=\sqrt2/2$
（直角坐标 $(1/2,1/2)$）。按公共部分口径，极坐标区域为
$$0\le\theta\le\frac{\pi}{4},\ 0\le r\le\sin\theta;
  \qquad
  \frac{\pi}{4}\le\theta\le\frac{\pi}{2},\ 0\le r\le\cos\theta.$$
故面积
$$\begin{aligned}
S&=\frac12\int_0^{\pi/4}\sin^2\theta\,d\theta
  +\frac12\int_{\pi/4}^{\pi/2}\cos^2\theta\,d\theta\\
&=\frac12\left(\frac{\pi}{8}-\frac14\right)
 +\frac12\left(\frac{\pi}{8}-\frac14\right)
 =\frac{\pi}{8}-\frac14=\frac{\pi-2}{8}.
\end{aligned}$$
（几何上这是两个半径 $1/2$、圆心距 $1/\sqrt2$ 的圆盘的公共部分。）
-/

/-- 第七题：该区域面积为 $\frac{\pi}{8}-\frac14$。 -/
abbrev p7_stmt : Prop :=
  area7 = Real.pi / 8 - 1 / 4

end

end awesome_exams.ma127.final.y2023_fall.p7
