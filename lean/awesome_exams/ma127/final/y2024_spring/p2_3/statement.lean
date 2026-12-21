module

public import awesome_exams.ma127.final.y2024_spring.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p2_3

@[expose] public section

/-!
# MA127 2024 春 期末 填空题 2-3

题面：曲面 $z=x\cos y-ye^x$ 在点 $(0,0,0)$ 处的切平面方程是
$\underline{\quad\quad\quad}$。

独立核算：$F(x,y,z)=x\cos y-ye^x-z$，
$$\nabla F=(\cos y-ye^x,\ -x\sin y-e^x,\ -1).$$
在 $(0,0,0)$ 处 $\nabla F=(1,-1,-1)$，且 $F(0,0,0)=0$，
故切平面为 $(x-0)-(y-0)-(z-0)=0$，即
$$x-y-z=0.$$
-/

/-- 2-3 题：$P$ 在曲面上，梯度为 $(1,-1,-1)$，切平面方程为
$x-y-z=0$。 -/
abbrev p2_3_stmt : Prop :=
  F23 point23 = 0 ∧
    gradF23 point23 = ![1, -1, -1] ∧
      ∀ q : P3, q ∈ tangentPlane23 point23 ↔ q 0 - q 1 - q 2 = 0

end

end awesome_exams.ma127.final.y2024_spring.p2_3
