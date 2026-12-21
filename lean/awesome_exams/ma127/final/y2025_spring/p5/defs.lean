module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p5

@[expose] public section

/-!
# MA127 2025 春 期末 第五题的给定对象

题面：求函数 $f(x,y)=x e^{-\frac{x^2+y^2}{2}}$ 的所有局部极值。
这里 $f$ 视为 $\mathbb R^2\to\mathbb R$（坐标用有序对 $(x,y)$），
局部极值按 Mathlib 的 `IsLocalMax` / `IsLocalMin` 定义。
-/

/-- 题设函数 $f(x,y)=x e^{-(x^2+y^2)/2}$。 -/
noncomputable def f5 (p : ℝ × ℝ) : ℝ :=
  p.1 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)

end

end awesome_exams.ma127.final.y2025_spring.p5
