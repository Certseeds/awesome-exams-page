module

public import awesome_exams.ma127.final.y2020_spring.p3_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p3_1

@[expose] public section

/-!
# MA127 2020 春 期末 3-1（填空题）

原题面：若一平面与曲面 $x^2-2y^2+z^2=2$ 相切，且平行于平面
$x-y+2z=0$，则该平面的方程为 $\underline{\quad\quad\quad}$。

答案：$x-y+2z=\pm3$（即 $x-y+2z=3$ 或 $x-y+2z=-3$）。

计算：设切点为 $(x,y,z)$，曲面法向量 $(2x,-4y,2z)=\lambda(1,-1,2)$，
得 $x=\lambda/2,\ y=\lambda/4,\ z=\lambda$。代入曲面方程
$$\frac{\lambda^2}{4}-\frac{\lambda^2}{8}+\lambda^2=2
\implies \frac{9}{8}\lambda^2=2
\implies \lambda=\pm\frac43.$$
于是平面常数 $d=x-y+2z=\frac{9}{4}\lambda=\pm3$。
-/

/-- 第 3-1 题：与曲面 $x^2-2y^2+z^2=2$ 相切且平行于 $x-y+2z=0$ 的
平面方程为 $x-y+2z=3$ 或 $x-y+2z=-3$。 -/
abbrev p3_1_stmt : Prop :=
  ∀ d : ℝ, IsTangentPlane3_1 d ↔ d = 3 ∨ d = -3

end

end awesome_exams.ma127.final.y2020_spring.p3_1
