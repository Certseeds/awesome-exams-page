module

public import awesome_exams.ma127.final.y2023_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p2_1

@[expose] public section

/-!
# MA127 2023 春 期末 填空题 2-1

题面：曲面 $xyz+e^{z+x}=0$ 在点 $(1,1,-1)$ 处的切平面的方程是
$\underline{\quad\quad\quad}$。

独立计算：$F(x,y,z)=xyz+e^{z+x}$，
$\nabla F=(yz+e^{z+x},\ xz,\ xy+e^{z+x})$；
在 $(1,1,-1)$ 处 $\nabla F=(0,-1,2)$，
故切平面为 $0(x-1)-(y-1)+2(z+1)=0$，即
$y-2z-3=0$（等价地 $y-2z=3$ 或 $-y+2z+3=0$）。
-/

/-- 2-1 题：$P$ 在曲面上，梯度为 $(0,-1,2)$，切平面方程为
$y-2z-3=0$。 -/
abbrev p2_1_stmt : Prop :=
  F21 point21 = 0 ∧
    gradF21 point21 = ![0, -1, 2] ∧
      ∀ q : P3,
        q ∈ tangentPlane21 point21 ↔ q 1 - 2 * q 2 - 3 = 0

end

end awesome_exams.ma127.final.y2023_spring.p2_1
