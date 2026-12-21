module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p4

open MeasureTheory

@[expose] public section

/-!
# MA127 2020 春 期末 第 4 题的给定对象

原题面：求位于圆 $r=3\sin\theta$ 内部、心形线 $r=1+\sin\theta$ 外部
的区域面积。

形式化口径：
- 在直角坐标下，圆 $r=3\sin\theta$（即 $r^2=3r\sin\theta$）的内部对应
  $x^2+y^2\le 3y$；心形线 $r=1+\sin\theta$（即 $r^2=r+r\sin\theta$）的外部对应
  $x^2+y^2\ge\sqrt{x^2+y^2}+y$；
- 二维区域 `region4 : Set (ℝ × ℝ)` 定义为同时满足上述两条件的平面点集；
- 区域面积 `polarArea4` 定义为该区域的二维实值 Lebesgue 测度 `volume.real region4`
  （即 `(volume region4).toReal`）。
-/

/-- 位于圆 $x^2+y^2\le 3y$ 内部且位于心形线 $x^2+y^2\ge\sqrt{x^2+y^2}+y$ 外部的二维区域。 -/
def region4 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    p.1 ^ 2 + p.2 ^ 2 ≤ 3 * p.2 ∧
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + p.2 ≤ p.1 ^ 2 + p.2 ^ 2}

/-- 第 4 题区域面积（二维 Lebesgue 测度 `volume.real region4`）。 -/
noncomputable def polarArea4 : ℝ :=
  volume.real region4

end

end awesome_exams.ma127.final.y2020_spring.p4
