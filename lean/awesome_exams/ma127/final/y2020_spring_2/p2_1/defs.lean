module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p2_1

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）2-1 的给定对象

$\mathbb R^3$ 中的向量用 `Fin 3 → ℝ` 表示，并定义标准内积、
欧氏范数与叉积。
-/

/-- $\mathbb R^3$ 中的向量。 -/
abbrev Vec3 := Fin 3 → ℝ

/-- $\mathbb R^3$ 中的标准内积 $u\cdot v$。 -/
def dotVec (u v : Vec3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- $\mathbb R^3$ 中向量的欧氏范数 $|v|=\sqrt{v\cdot v}$。 -/
noncomputable def normVec (v : Vec3) : ℝ :=
  Real.sqrt (dotVec v v)

/-- $\mathbb R^3$ 中的叉积 $u\times v$。 -/
def crossVec (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

end

end awesome_exams.ma127.final.y2020_spring_2.p2_1
