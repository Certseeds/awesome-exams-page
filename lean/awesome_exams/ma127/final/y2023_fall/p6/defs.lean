module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p6

open MeasureTheory

@[expose] public section

/-!
# MA127 2023 秋 期末 第六题的给定对象

题面：计算 $I=\iint_D x^2y^2\,dx\,dy$，
其中 $D$ 是由曲线 $x=\frac12$ 与 $y^2=2x$ 围成的平面区域。

用 `Fin 2 → ℝ` 的坐标 `0,1` 表示 $(x,y)$。
区域 $D$ 是抛物线 $x=y^2/2$ 与直线 $x=1/2$ 之间的有界闭区域，
等价于
$$D=\{(x,y): y^2\le 2x,\ x\le 1/2\}
 =\{(x,y): -1\le y\le1,\ y^2/2\le x\le1/2\}.$$
-/

/-- $\mathbb R^2$ 中的点，坐标 `0,1` 对应 $(x,y)$。 -/
abbrev P2 := Fin 2 → ℝ

/-- 由 $x=1/2$ 与 $y^2=2x$ 围成的有界区域。 -/
def region6 : Set P2 :=
  {p : P2 | p 1 ^ 2 ≤ 2 * p 0 ∧ p 0 ≤ 1 / 2}

/-- 第六题的二重积分 $\iint_D x^2y^2\,dx\,dy$。 -/
noncomputable def integral6 : ℝ :=
  ∫ p in region6, p 0 ^ 2 * p 1 ^ 2

end

end awesome_exams.ma127.final.y2023_fall.p6
