module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p8

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）8 的给定对象

函数 $f(x,y)=4xy^2-x^2y^2-xy^3=xy^2(4-x-y)$ 与闭三角形区域
$\{(x,y):x\ge0,\ y\ge0,\ x+y\le6\}$，其顶点为
$(0,0),(0,6),(6,0)$。
-/

/-- 二元函数 $f(x,y)=4xy^2-x^2y^2-xy^3$。 -/
def f8 (p : ℝ × ℝ) : ℝ :=
  4 * p.1 * p.2 ^ 2 - p.1 ^ 2 * p.2 ^ 2 - p.1 * p.2 ^ 3

/-- 闭三角形区域（顶点 $(0,0),(0,6),(6,0)$）。 -/
def region8 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 6}

end

end awesome_exams.ma127.final.y2020_spring_2.p8
