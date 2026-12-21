module

public import awesome_exams.ma127.final.y2020_spring_2.p3_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p3_1

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）3-1（填空题）

原题面：若平面 $3x+\lambda y-3z+16=0$ 与曲面 $3x^2+y^2+z^2=16$
相切，则 $\lambda=$ ____。

计算：设切点为 $(x_0,y_0,z_0)$。切平面方程为
$3x_0x+y_0y+z_0z=16$，与题设平面比较得
$(x_0,y_0,z_0)=(-1,-\lambda,3)$；代入椭球面方程
$3+\lambda^2+9=16$，得 $\lambda^2=4$，即 $\lambda=\pm2$。
反之 $\lambda=\pm2$ 时相应的平面确实与椭球面相切。

本命题给出充要条件：平面相切当且仅当 $\lambda=2$ 或 $\lambda=-2$。
-/

/-- 3-1：平面与椭球面相切当且仅当 $\lambda=\pm2$。 -/
abbrev p3_1_stmt : Prop :=
  ∀ lam : ℝ, IsTangentPlane3_1 lam ↔ (lam = 2 ∨ lam = -2)

end

end awesome_exams.ma127.final.y2020_spring_2.p3_1
