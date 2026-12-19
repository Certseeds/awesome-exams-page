module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p5

@[expose] public section

/-!
# MA102a 2024 春 期末 第 5 题的给定对象

约束条件为 $x+y+z=12$ 与 $x^2+y^2+z^2=56$，目标函数为 $f(x,y,z)=x+3y+5z$。
-/

/-- 第 5 题的约束条件 $x+y+z=12$ 且 $x^2+y^2+z^2=56$。 -/
def feasible (x y z : ℝ) : Prop :=
  x + y + z = 12 ∧ x ^ 2 + y ^ 2 + z ^ 2 = 56

/-- 第 5 题的目标函数 $f(x,y,z)=x+3y+5z$。 -/
def objective (x y z : ℝ) : ℝ :=
  x + 3 * y + 5 * z

end

end awesome_exams.ma102a.final.y2024_spring.p5
