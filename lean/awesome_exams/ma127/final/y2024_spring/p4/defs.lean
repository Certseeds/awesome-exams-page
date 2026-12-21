module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p4

@[expose] public section

/-!
# MA127 2024 春 期末 第四题的给定对象

题面：求函数 $f(x,y)=x^2+y^2+xy^2+2$ 的所有局部极值。
这里 $f$ 视为 $\mathbb R^2\to\mathbb R$（坐标用有序对 $(x,y)$），
局部极值按 Mathlib 的 `IsLocalMin` / `IsLocalMax` 定义。
-/

/-- 题设函数 $f(x,y)=x^2+y^2+xy^2+2$。 -/
def f4 (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2 ^ 2 + 2

end

end awesome_exams.ma127.final.y2024_spring.p4
