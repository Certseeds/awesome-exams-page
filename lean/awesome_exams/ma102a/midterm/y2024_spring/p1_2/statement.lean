module

public import awesome_exams.ma102a.midterm.y2024_spring.p1_2.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Algebra.Order.Field.Power

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p1_2

@[expose] public section

/-!
# MA102a 2024 春 期中 第 1-2 题

题面：

求函数 $f(x,y)=\sqrt{1-x^{2}}+\sqrt{y^{2}-1}$ 于点 $D=(\frac{1}{2},-\frac{3}{2})$ 处,
沿方向 $u=(\frac{\sqrt{3}}{2},\frac{1}{2})$ 的方向导数 $\frac{\partial f}{\partial u}(p)$。
-/

/-- 1-2：从 $D=(1/2,-3/2)$ 出发沿单位向量 $(\sqrt3/2,1/2)$ 的射线，
在 $t=0$ 处导数存在，即方向导数为 $-\frac{1}{2}-\frac{3}{10}\sqrt{5}$。 -/
abbrev p1_2_stmt : Prop :=
  HasDerivAt
    (fun t : ℝ => f (1 / 2 + t * (Real.sqrt 3 / 2), -3 / 2 + t * (1 / 2)))
    (-1 / 2 - 3 / 10 * Real.sqrt 5) 0

end

end awesome_exams.ma102a.midterm.y2024_spring.p1_2
