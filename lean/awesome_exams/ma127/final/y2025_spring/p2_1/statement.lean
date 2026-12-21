module

public import awesome_exams.ma127.final.y2025_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p2_1

@[expose] public section

/-!
# MA127 2025 春 期末 填空题 2-1

题面：曲面 $z=x^{2}(1-\sin y)+y^{2}(1-\sin x)$ 在点 $(1,0,1)$ 处的
切平面方程是 $\underline{\quad\quad\quad}$。

独立核算：令 $F(x,y,z)=x^2(1-\sin y)+y^2(1-\sin x)-z$，则
$$F_x=2x(1-\sin y)-y^2\cos x,\qquad
  F_y=-x^2\cos y+2y(1-\sin x),\qquad
  F_z=-1.$$
在 $(1,0,1)$ 处 $F=0$、
$\nabla F=(2,-1,-1)$，故切平面为
$$2(x-1)-(y-0)-(z-1)=0\iff 2x-y-z=1.$$
-/

/-- 2-1 题：$P$ 在曲面上，梯度为 $(2,-1,-1)$，切平面方程为
$2x-y-z=1$。 -/
abbrev p2_1_stmt : Prop :=
  F21 point21 = 0 ∧
    gradF21 point21 = ![2, -1, -1] ∧
      ∀ q : P3,
        q ∈ tangentPlane21 point21 ↔ 2 * q 0 - q 1 - q 2 = 1

end

end awesome_exams.ma127.final.y2025_spring.p2_1
