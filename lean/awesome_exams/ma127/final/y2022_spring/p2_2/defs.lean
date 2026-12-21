module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p2_2

@[expose] public section

/-!
# MA127 2022 春 期末 填空题 2-2 的给定对象

题面：求
$$\lim_{(x,y)\to(0,0)}\frac{\sin(xy^2)}{x^2+y^2}.$$
这里 `f22` 在原点按 Lean 的实数除法约定取 $0/0=0$；极限值与原点函数值无关。
-/

/-- 二元函数 $\dfrac{\sin(xy^2)}{x^2+y^2}$。 -/
noncomputable def f22 (p : ℝ × ℝ) : ℝ :=
  Real.sin (p.1 * p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2)

end

end awesome_exams.ma127.final.y2022_spring.p2_2
