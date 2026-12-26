module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p6

@[expose] public section

open MeasureTheory

/-!
# 2019 秋 MA117 期中 第六大题

题面：求由曲线 $x = 12(y^2 - y^3)$（$0 \le y \le 1$）与 $y$ 轴围成的区域
绕直线 $y = 2$ 旋转一周所得旋转体的体积。

区域分析：在 $y \in [0,1]$ 上 $12(y^2-y^3) \ge 0$，故平面区域 $D$ 为
$0 \le y \le 1$、$0 \le x \le 12(y^2-y^3)$。
旋转轴 $y=2$ 平行于 $x$ 轴，三维点 $(x, u, v)$ 满足 $x=p.1$，
到旋转轴的距离为 $r = \sqrt{(u-2)^2 + v^2}$；取原区域所在半平面 $u \le 2$ 的原像
$y = 2 - r$（当 $y \in [0,1]$ 时 $r \in [1,2]$）。

体积核算（圆柱壳法）：
$$V = \int_0^1 2\pi (2 - y) \cdot 12(y^2 - y^3)\,dy = \frac{14\pi}{5}.$$
-/

/-- 曲线 $x = 12(y^2-y^3)$ 与 $y$ 轴围成的平面区域，坐标顺序为 $(x, y)$。 -/
def region6 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 12 * (p.2 ^ 2 - p.2 ^ 3)}

/-- 平面区域 `D` 绕水平直线 $y=2$ 旋转所得的三维点集，三维坐标为 `(x, u, v)`。 -/
noncomputable def revolveY2 (D : Set (ℝ × ℝ)) : Set (ℝ × (ℝ × ℝ)) :=
  {p | (p.1, 2 - Real.sqrt ((p.2.1 - 2) ^ 2 + p.2.2 ^ 2)) ∈ D}

/-- 第 6 题命题：旋转体的三维 Lebesgue 体积为 `14π/5`。 -/
abbrev p6_stmt : Prop :=
  MeasureTheory.volume (revolveY2 region6) = ENNReal.ofReal (14 * Real.pi / 5)

end

end awesome_exams.ma117.midterm.y2019_fall.p6
