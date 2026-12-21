module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p1_3

@[expose] public section

/-!
# MA127 2020 春 期末 1-3 的给定对象

原题面：若 $u\ne0$，且 $u\times v=u\times w$、$u\cdot v=u\cdot w$，
则 $v=w$。
-/

/-- $\mathbb R^3$ 中的向量（坐标按 `0,1,2` 取值）。 -/
abbrev Vec3 := Fin 3 → ℝ

/-- $\mathbb R^3$ 中两向量的标准内积。 -/
def dot3 (u v : Vec3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- $\mathbb R^3$ 中两向量的叉积。 -/
def cross3 (u v : Vec3) : Vec3 :=
  ![
    u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0
  ]

end

end awesome_exams.ma127.final.y2020_spring.p1_3
