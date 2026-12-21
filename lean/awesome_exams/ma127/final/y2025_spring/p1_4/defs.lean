module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p1_4

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2025 春 期末 选择题 1-4 的给定对象

题面考察二重极限
$$\lim_{(x,y)\to(0,0)}\frac{\sin(x^4y^2)}{(x^4+y^2)^2}.$$
这里 `f14` 为极限（商）函数。注意在原点表达式为 $0/0$，
Lean 中除法对零分母取值为 $0$，但极限只依赖去心邻域，故不影响命题。
-/

/-- 第 1-4 题的函数
$\dfrac{\sin(x^4y^2)}{(x^4+y^2)^2}$。 -/
noncomputable def f14 (p : ℝ × ℝ) : ℝ :=
  Real.sin (p.1 ^ 4 * p.2 ^ 2) / (p.1 ^ 4 + p.2 ^ 2) ^ 2

end

end awesome_exams.ma127.final.y2025_spring.p1_4
