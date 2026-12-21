module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p8

open MeasureTheory

@[expose] public section

/-!
# MA127 2023 秋 期末 第八题的给定对象

题面：求由曲面
$$S_1=\{(x,y,z):x^2+y^2+4z^2=9,\ z\ge0\},\qquad
  S_2=\{(x,y,z):z=\sqrt{x^2+y^2}\}$$
围成的立体的体积。

建模说明：
$S_1$ 是上半椭球面，$S_2$ 是顶点在原点的圆锥面。二者交于
$x^2+y^2=z^2$ 与 $x^2+y^2+4z^2=9$ 给出的圆 $z=3/\sqrt5$、
$x^2+y^2=9/5$。$S_1$ 与 $S_2$ 所围成的闭立体是上半椭球内部且在圆锥
内部（即 $z\ge\sqrt{x^2+y^2}$）的区域：
$$V=\{(x,y,z):x^2+y^2+4z^2\le9,\ \sqrt{x^2+y^2}\le z\}.$$
该区域在 $z=0$ 处仅含原点，边界恰由 $S_2$ 的一部分与 $S_1$ 的一部分组成。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 第八题中被 $S_1$ 与 $S_2$ 围成的立体区域。 -/
def solid8 : Set P3 :=
  {p : P3 |
    p 0 ^ 2 + p 1 ^ 2 + 4 * p 2 ^ 2 ≤ 9 ∧
      Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≤ p 2}

/-- 第八题中立体的体积。 -/
noncomputable def volume8 : ℝ :=
  ∫ _ in solid8, (1 : ℝ)

end

end awesome_exams.ma127.final.y2023_fall.p8
