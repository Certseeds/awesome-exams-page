module

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p3

@[expose] public section

/-!
# MA102a 2021 春 期中 第三题：区域与旋转体定义

原题面：求曲线 $x = y^2 - 1$ 和 $x - y = 11$ 在上半平面围成的图形
绕 $x$ 轴旋转一周所得旋转体的体积。
两曲线交于 $(15, 4)$（另一交点 $(8, -3)$ 舍去），
与 $x$ 轴分别交于 $(-1, 0)$、$(11, 0)$。
-/

/-- 上半平面内由 $x = y^2 - 1$ 与 $x = y + 11$ 围成的平面区域
$D = \{(x, y) \mid 0 \le y,\ y^2 - 1 \le x \le y + 11\}$。 -/
def region : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ^ 2 - 1 ≤ p.1 ∧ p.1 ≤ p.2 + 11}

/-- 平面点集 $D$ 绕 $x$ 轴旋转一周所得的三维点集：
三维点 $(x, y, z)$（Lean 中为 `ℝ × (ℝ × ℝ)`，即 `(p.1, p.2.1, p.2.2)`）
属于旋转体当且仅当 $(x, \sqrt{y^2 + z^2}) \in D$，
即到 $x$ 轴的距离落在该 $x$ 对应的截面半径范围内。 -/
noncomputable def revolveX (D : Set (ℝ × ℝ)) : Set (ℝ × (ℝ × ℝ)) :=
  {p : ℝ × (ℝ × ℝ) | (p.1, Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ∈ D}

end

end awesome_exams.ma102a.midterm.y2021_spring.p3
