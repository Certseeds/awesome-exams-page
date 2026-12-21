module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p6

open MeasureTheory

@[expose] public section

/-!
# MA127 2022 春 期末 第六题的给定对象

题面：计算 $\iint_D xy\,dx\,dy$，其中 $D$ 是由曲线
$x^2+y^2=2x+2y$ 围成的圆盘。
配方得 $D=\{(x,y)\mid (x-1)^2+(y-1)^2\le2\}$。
这里用 `Fin 2 → ℝ` 的坐标 `0,1` 表示 $(x,y)$。
-/

/-- $\mathbb R^2$ 中的点，坐标 `0,1` 对应 $(x,y)$。 -/
abbrev P2 := Fin 2 → ℝ

/-- 由曲线 $x^2+y^2=2x+2y$ 围成的圆盘。 -/
def region6 : Set P2 :=
  {p | p 0 ^ 2 + p 1 ^ 2 ≤ 2 * p 0 + 2 * p 1}

/-- 第六题的二重积分 $\iint_D xy\,dx\,dy$。 -/
noncomputable def integral6 : ℝ :=
  ∫ p in region6, p 0 * p 1

end

end awesome_exams.ma127.final.y2022_spring.p6
