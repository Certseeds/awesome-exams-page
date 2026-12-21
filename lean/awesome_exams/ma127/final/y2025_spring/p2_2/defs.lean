module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA127 2025 春 期末 填空题 2-2 的给定对象

题面：设 $D=\{(x,y)\mid x^2+y^2\le1\}$，计算
$\iint_D(x^2+y^2)\,dx\,dy$。
这里用 `Fin 2 → ℝ` 的坐标 `0,1` 表示 $(x,y)$，`disk22` 为单位闭圆盘，
`integral22` 为二维 Lebesgue 积分。
-/

/-- $\mathbb R^2$ 中的点，坐标 `0,1` 对应 $(x,y)$。 -/
abbrev P2 := Fin 2 → ℝ

/-- 单位闭圆盘 $D=\{(x,y)\mid x^2+y^2\le1\}$。 -/
def disk22 : Set P2 :=
  {p : P2 | p 0 ^ 2 + p 1 ^ 2 ≤ 1}

/-- 题设二重积分 $\iint_D(x^2+y^2)\,dx\,dy$。 -/
noncomputable def integral22 : ℝ :=
  ∫ p in disk22, p 0 ^ 2 + p 1 ^ 2

end

end awesome_exams.ma127.final.y2025_spring.p2_2
