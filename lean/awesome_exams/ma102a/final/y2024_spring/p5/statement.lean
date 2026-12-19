module

public import awesome_exams.ma102a.final.y2024_spring.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p5

@[expose] public section

/-!
# MA102a 2024 春 期末 第 5 题

题面：设实数 $x,y,z$ 满足条件 $x+y+z=12$，$x^2+y^2+z^2=56$。用 Lagrange 乘数法，
求函数 $f(x,y,z)=x+3y+5z$ 在前述条件下的最大值。

形式化约定：

- 结论断言：对所有满足约束的实数 $x,y,z$ 有 $f(x,y,z)\le 44$，且存在满足约束的
  点使 $f=44$；即最大值为 $44$。
- 证明可直接用代数不等式而不必显式写下 Lagrange 乘数过程。
-/

/-- 第 5 题：在约束下 $f(x,y,z)=x+3y+5z$ 的最大值为 $44$。 -/
abbrev p5_stmt : Prop :=
  (∀ x y z : ℝ, feasible x y z → objective x y z ≤ 44) ∧
    (∃ x y z : ℝ, feasible x y z ∧ objective x y z = 44)

end

end awesome_exams.ma102a.final.y2024_spring.p5
