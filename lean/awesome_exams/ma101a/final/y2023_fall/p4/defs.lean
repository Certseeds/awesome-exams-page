module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p4

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 4 题的给定对象：单位圆内接等腰三角形

原题面：求单位圆的内接等腰三角形面积的最大可能值。

本文件直接在欧氏平面 $\mathbb{R}^2$（以 `ℝ × ℝ` 表示）上给出原始几何定义：
- `OnUnitCircle P`：点 $P=(x,y)$ 位于单位圆 $x^2+y^2=1$ 上；
- `distSq P Q`：两点间距离的平方 $(x_1-x_2)^2+(y_1-y_2)^2$；
- `IsIsosceles A B C`：三点构成的三角形至少有两条边相等；
- `IsInscribedIsosceles A B C`：三顶点均在单位圆上且构成等腰三角形；
- `triangleArea A B C`：由三点 $A,B,C$ 决定的三角形面积
  $\frac12 |\det(B-A, C-A)|$。

所有定义均直接刻画原题几何对象，不包含任何预先参数化或旋转对称归约。
-/

/-- 欧氏平面上的点。 -/
abbrev Point2 := ℝ × ℝ

/-- 平面上两点的平方距离。 -/
def distSq (P Q : Point2) : ℝ :=
  (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

/-- 点 $P=(x,y)$ 位于单位圆 $x^2+y^2=1$ 上。 -/
def OnUnitCircle (P : Point2) : Prop :=
  P.1 ^ 2 + P.2 ^ 2 = 1

/-- 三点 $A,B,C$ 构成等腰三角形（至少有两条边长相等，以平方距离等价刻画）。 -/
def IsIsosceles (A B C : Point2) : Prop :=
  distSq A B = distSq A C ∨ distSq B A = distSq B C ∨ distSq C A = distSq C B

/-- 三点 $A,B,C$ 构成单位圆内接等腰三角形。 -/
def IsInscribedIsosceles (A B C : Point2) : Prop :=
  OnUnitCircle A ∧ OnUnitCircle B ∧ OnUnitCircle C ∧ IsIsosceles A B C

/-- 三点 $A,B,C$ 所围三角形的面积 $\frac12 |\det(B-A, C-A)|$。 -/
noncomputable def triangleArea (A B C : Point2) : ℝ :=
  |(B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)| / 2

end

end awesome_exams.ma101a.final.y2023_fall.p4
