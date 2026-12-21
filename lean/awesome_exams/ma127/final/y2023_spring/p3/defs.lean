module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p3

@[expose] public section

/-!
# MA127 2023 春 期末 第三题的给定对象

题面：求函数 $f(x,y)=x^3+2y^2-3x-12y$ 的所有极值。

这里 $f$ 视为 $\mathbb R^2\to\mathbb R$（坐标用有序对 $(x,y)$），
极值按 `IsLocalMin` / `IsLocalMax` 的局部极值定义。
-/

/-- 题设函数 $f(x,y)=x^3+2y^2-3x-12y$。 -/
def f3 (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 3 + 2 * p.2 ^ 2 - 3 * p.1 - 12 * p.2

end

end awesome_exams.ma127.final.y2023_spring.p3
