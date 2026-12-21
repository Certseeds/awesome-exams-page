module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p7

open MeasureTheory

@[expose] public section

/-!
# MA127 2023 秋 期末 第七题的给定对象

题面：求由曲线 $r=\sin\theta$ 与 $r=\cos\theta$ 所围成区域的面积。

建模说明（歧义处理）：
两条闭曲线相交于极点和 $(1/2,1/2)$，把平面分成若干有界区域。
按微积分中“两曲线所围成的图形（公共部分）”的通常口径，
取两圆盘的公共部分，即两曲线之间满足
$0\le r\le\min(\sin\theta,\cos\theta)$ 的透镜形区域。
换成直角坐标：
- $r\le\sin\theta$ 等价于 $x^2+y^2\le y$；
- $r\le\cos\theta$ 等价于 $x^2+y^2\le x$。
故区域取 `region7 = {x^2+y^2≤x ∧ x^2+y^2≤y}`。
（若改取两圆盘之并，面积为 $3\pi/8+1/4$；本文件采用公共部分口径。）
-/

/-- $\mathbb R^2$ 中的点，坐标 `0,1` 对应 $(x,y)$。 -/
abbrev P2 := Fin 2 → ℝ

/-- 两圆盘 $x^2+y^2\le x$ 与 $x^2+y^2\le y$ 的公共区域，
即由 $r=\sin\theta$ 与 $r=\cos\theta$ 围成的透镜形区域。 -/
def region7 : Set P2 :=
  {p : P2 |
    p 0 ^ 2 + p 1 ^ 2 ≤ p 0 ∧
      p 0 ^ 2 + p 1 ^ 2 ≤ p 1}

/-- 第七题区域 `region7` 的面积。 -/
noncomputable def area7 : ℝ :=
  ∫ _ in region7, (1 : ℝ)

end

end awesome_exams.ma127.final.y2023_fall.p7
