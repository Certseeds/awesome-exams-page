module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA127 2022 春 期末 填空题 2-3 的给定对象

题面：区域 $D=\{(x,y)\mid x^2+y^2\le1\}$，求
$\iint_D e^{-x^2-y^2}\,dx\,dy$。
这里用 `Fin 2 → ℝ` 的坐标 `0,1` 表示 $(x,y)$，积分是关于二维 Lebesgue 测度的集合积分。
-/

/-- $\mathbb R^2$ 中的点，坐标 `0,1` 分别对应 $x,y$。 -/
abbrev P2 := Fin 2 → ℝ

/-- 闭单位圆盘 $D=\{(x,y)\mid x^2+y^2\le1\}$。 -/
def disk23 : Set P2 :=
  {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1}

/-- 2-3 题的二重积分 $\iint_D e^{-x^2-y^2}\,dx\,dy$。 -/
noncomputable def integral23 : ℝ :=
  ∫ p in disk23, Real.exp (-(p 0 ^ 2 + p 1 ^ 2))

end

end awesome_exams.ma127.final.y2022_spring.p2_3
