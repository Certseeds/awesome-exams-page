module

public import awesome_exams.ma127.final.y2023_fall.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p4

@[expose] public section

/-!
# MA127 2023 秋 期末 第四题

题面：求曲面 $xy+z+2^{xy}=4$ 在点 $(1,1,1)$ 处的切平面与法线方程。

独立核算：点 $(1,1,1)$ 满足 $1\cdot1+1+2^{1}=4$，在曲面上。
令 $G(x,y,z)=xy+z+2^{xy}-4$，利用 $2^{xy}=e^{xy\ln2}$ 得
$$\nabla G=(y+y\,2^{xy}\ln2,\ x+x\,2^{xy}\ln2,\ 1).$$
在 $(1,1,1)$ 处
$$c:=1+2\ln2,\qquad \nabla G(1,1,1)=(c,c,1).$$
故切平面方程为
$$c(x-1)+c(y-1)+(z-1)=0,$$
即 $c(x+y-2)+z-1=0$；
法线方程为参数式
$$(x,y,z)=(1,1,1)+t(c,c,1)\quad(t\in\mathbb R),$$
即对称式
$\dfrac{x-1}{c}=\dfrac{y-1}{c}=\dfrac{z-1}{1}$
（或 $x-1=y-1$，$c(z-1)=x-1$）。
-/

/-- 第四题：$(1,1,1)$ 在曲面上，梯度为 $(c,c,1)$（$c=1+2\ln2$），
且给出切平面与法线的完整刻画。 -/
abbrev p4_stmt : Prop :=
  G4 point4 = 0 ∧
    gradG4 point4 = ![1 + 2 * Real.log 2, 1 + 2 * Real.log 2, 1] ∧
      (∀ q : P3, q ∈ tangentPlane4 ↔
        (1 + 2 * Real.log 2) * (q 0 - 1) +
            (1 + 2 * Real.log 2) * (q 1 - 1) + (q 2 - 1) = 0) ∧
        (∀ q : P3, q ∈ normalLine4 ↔
          ∃ t : ℝ,
            q 0 = 1 + t * (1 + 2 * Real.log 2) ∧
              q 1 = 1 + t * (1 + 2 * Real.log 2) ∧
                q 2 = 1 + t)

end

end awesome_exams.ma127.final.y2023_fall.p4
