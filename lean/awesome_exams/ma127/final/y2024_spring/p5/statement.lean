module

public import awesome_exams.ma127.final.y2024_spring.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p5

@[expose] public section

/-!
# MA127 2024 春 期末 第五题

题面：利用变换计算
$$\iint_R(x-y)^2\sin^2(x+y)\,dx\,dy,$$
其中 $R$ 是以 $(\pi,0)$、$(2\pi,\pi)$、$(\pi,2\pi)$、
$(0,\pi)$ 为顶点的平行四边形。

独立核算：令 $u=x-y$、$v=x+y$，则 $x=(u+v)/2$、$y=(v-u)/2$，
绝对值雅可比行列式为 $1/2$；四个顶点对应
$(u,v)=(\pi,\pi),(\pi,3\pi),(-\pi,3\pi),(-\pi,\pi)$，
故区域化为 $-\pi\le u\le\pi$、$\pi\le v\le3\pi$。于是
$$\iint_R(x-y)^2\sin^2(x+y)\,dx\,dy
 =\frac12\int_{-\pi}^{\pi}u^2\,du\int_{\pi}^{3\pi}\sin^2v\,dv.$$
其中 $\int_{-\pi}^{\pi}u^2\,du=\frac{2\pi^3}{3}$，
$\int_{\pi}^{3\pi}\sin^2v\,dv=\pi$，故积分为
$$\frac12\cdot\frac{2\pi^3}{3}\cdot\pi=\frac{\pi^4}{3}.$$
-/

/-- 第五题：该二重积分为 $\pi^4/3$。 -/
abbrev p5_stmt : Prop :=
  integral5 = Real.pi ^ 4 / 3

end

end awesome_exams.ma127.final.y2024_spring.p5
