module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p9

open MeasureTheory

@[expose] public section

/-!
# MA127 2020 春 期末 第 9 题的给定对象

原题面：计算三重积分
$\iiint_D z\sqrt{x^2+y^2+z^2}\,dV$，
其中 $D$ 为由上方平面 $z=1$ 与下方锥面 $z=\sqrt{x^2+y^2}$ 围成的立体。

形式化口径：
- 区域 `region9 : Set P3` 直接按直角坐标定义为
  $\sqrt{x^2+y^2}\le z\le1$；
- `tripleIntegral9` 定义为 `region9` 上的真实三维 Bochner 积分
  $\iiint_D z\sqrt{x^2+y^2+z^2}\,dV$。
-/

/-- $\mathbb R^3$ 中的点（坐标按 `0,1,2` 取值）。 -/
abbrev P3 := Fin 3 → ℝ

/-- 第 9 题区域 $D:\ \sqrt{x^2+y^2}\le z\le1$。 -/
def region9 : Set P3 :=
  {p : P3 | Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) ≤ p 2 ∧ p 2 ≤ 1}

/-- 第 9 题的三重积分 $\iiint_D z\sqrt{x^2+y^2+z^2}\,dV$（直角坐标三维 Bochner 积分）。 -/
noncomputable def tripleIntegral9 : ℝ :=
  ∫ p in region9, p 2 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)

end

end awesome_exams.ma127.final.y2020_spring.p9
