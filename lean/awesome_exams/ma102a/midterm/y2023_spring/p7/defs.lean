module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p7

@[expose] public section

/-!
# MA102a 2023 春 期中 第七题 的给定函数

原题面：
设 $f(x, y) = \frac{x^{3} y}{x^{6}+y^{2}}$（$(x,y)\neq(0,0)$），
在原点 $(x,y)=(0,0)$ 处 $f(0,0)=0$。
试证明：$f(x, y)$ 于 $(0,0)$ 处沿任何方向的方向导数皆存在并且相等，
但 $f(x, y)$ 于 $(0,0)$ 处不连续。
-/

/-- 第七题函数：原点处取 $0$，非原点处为 $\dfrac{x^3 y}{x^6 + y^2}$。
非原点处 $x^6 + y^2 > 0$ 恒正，故分母不为零。 -/
noncomputable def f (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then 0 else p.1 ^ 3 * p.2 / (p.1 ^ 6 + p.2 ^ 2)

end

end awesome_exams.ma102a.midterm.y2023_spring.p7
