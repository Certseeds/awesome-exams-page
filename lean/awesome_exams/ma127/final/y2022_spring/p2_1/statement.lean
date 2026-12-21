module

public import awesome_exams.ma127.final.y2022_spring.p2_1.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p2_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2022 春 期末 填空题 2-1

题面：若函数 $z=z(x,y)$ 由方程
$$x^2-2y^2+z^2-4x+2z-5=0$$
确定，求 $\left.\frac{\partial z}{\partial y}\right|_{(5,2,2)}$。

隐函数求导：$F_y=-4y$，$F_z=2z+2$，在 $(5,2,2)$ 处
$F_y=-8$，$F_z=6$，故
$$z_y=-\frac{F_y}{F_z}=\frac{8}{6}=\frac43.$$
-/

/-- 2-1 题：存在满足条件的隐函数，且任意该隐函数在 $(5,2,2)$ 处的 $\partial z/\partial y$ 等于 $4/3$。 -/
abbrev p2_1_stmt : Prop :=
  (∃ z : ℝ → ℝ → ℝ, SatisfiesImplicit21 z) ∧
    ∀ z : ℝ → ℝ → ℝ,
      SatisfiesImplicit21 z →
        deriv (fun y : ℝ => z 5 y) 2 = 4 / 3

end

end awesome_exams.ma127.final.y2022_spring.p2_1
