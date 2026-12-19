module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p2

@[expose] public section

/-!
# MA102a 2023 春 期末 第 2 题（2-1、2-2）的给定对象

- 2-1：平面三点 $(x_i,y_i)$ 及到三点距离平方和函数 $F(x,y)$，重心。
- 2-2：给定三点 $(1/2,-1/5),(-3/10,1/2),(-1/5,-3/10)$，椭圆周
  $\frac{x^2}{4}+y^2=1$ 及相应距离平方和函数。
-/

/-- 平面点（坐标分量 `1` 为 $x$，`2` 为 $y$）。 -/
abbrev P2 := ℝ × ℝ

/-- 两点欧氏距离的平方。 -/
def sqDist (p q : P2) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- 2-1 中的目标函数：到三点距离平方之和。 -/
def F21 (p₁ p₂ p₃ p : P2) : ℝ :=
  sqDist p p₁ + sqDist p p₂ + sqDist p p₃

/-- 2-1 中三点所构成三角形的重心。 -/
noncomputable def centroid (p₁ p₂ p₃ : P2) : P2 :=
  ((p₁.1 + p₂.1 + p₃.1) / 3, (p₁.2 + p₂.2 + p₃.2) / 3)

/-- 三点共线（行列式为零）。 -/
def collinear (p₁ p₂ p₃ : P2) : Prop :=
  (p₂.1 - p₁.1) * (p₃.2 - p₁.2) - (p₂.2 - p₁.2) * (p₃.1 - p₁.1) = 0

/-- 2-2 中的三个给定点。 -/
noncomputable def ptA22 : P2 := ((1 : ℝ) / 2, -(1 : ℝ) / 5)

noncomputable def ptB22 : P2 := (-(3 : ℝ) / 10, (1 : ℝ) / 2)

noncomputable def ptC22 : P2 := (-(1 : ℝ) / 5, -(3 : ℝ) / 10)

/-- 2-2 中的目标函数：椭圆周上的点到给定三点的距离平方和。 -/
noncomputable def G22 (p : P2) : ℝ :=
  sqDist p ptA22 + sqDist p ptB22 + sqDist p ptC22

/-- 2-2 中的椭圆周 $\frac{x^2}{4}+y^2=1$。 -/
noncomputable def ellipse22 : Set P2 :=
  {p | p.1 ^ 2 / 4 + p.2 ^ 2 = 1}

end

end awesome_exams.ma102a.final.y2023_spring.p2
