module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p2

open MeasureTheory

@[expose] public section

/-!
# MA102a 2025 春 期中 第二大题的给定对象

题面：设 $l$ 是平面直角坐标系中的曲线 $y=1-|x|^{3/2}$（$-1\le x\le 1$）。
2-1 求 $l$ 的弧长；2-2 求 $l$ 绕 $x$ 轴旋转一周所得的旋转体的体积。

建模说明：
- `curveY x` 用 `Real.rpow` 定义：`|x| ^ (3 / 2 : ℝ)`。因 `|x| ≥ 0` 且
  `Real.rpow 0 (3/2) = 0`，`curveY` 在 `x = 0` 处取值为 `1`，在 $\mathbb{R}$ 上处处有定义且连续。
- `region2` 为曲线下方、$x$ 轴上方、$-1\le x\le 1$ 之间的平面区域。
- `revolveX` 沿用 2024 春 p5 的定义；`revolveBody` 为 `region2` 绕 $x$ 轴旋转一周的三维点集。
-/

/-- 曲线母线函数 $y(x)=1-|x|^{3/2}$（使用实幂 `Real.rpow`）。 -/
noncomputable def curveY (x : ℝ) : ℝ := 1 - (|x| : ℝ) ^ (3 / 2 : ℝ)

/-- 曲线与 $x$ 轴围成的平面区域 $\{(x,y)\mid -1\le x\le 1,\ 0\le y\le y(x)\}$。 -/
noncomputable def region2 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ curveY p.1}

/-- 二维平面点集 $D$ 绕 $x$ 轴旋转一周所得三维点集。 -/
noncomputable def revolveX (D : Set (ℝ × ℝ)) : Set (ℝ × (ℝ × ℝ)) :=
  {p : ℝ × (ℝ × ℝ) | (p.1, Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ∈ D}

/-- 曲线 $l$ 与 $x$ 轴围成区域绕 $x$ 轴旋转一周所得的旋转体。 -/
noncomputable def revolveBody : Set (ℝ × (ℝ × ℝ)) := revolveX region2

end

end awesome_exams.ma102a.midterm.y2025_spring.p2
