module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p4

@[expose] public section

/-!
# MA117 2022 秋 期末 第 4 题（计算题）的给定对象

原题面：
- 4-1：求由曲线 $y=x^2-2x$、$y=0$、$x=1$、$x=3$ 围成的区域的面积；
- 4-2：求 4-1 中区域绕 $y$ 轴旋转所得旋转体的体积。

区域分析：$y=x^2-2x=x(x-2)$，零点为 $x=0,2$。
在 $x\in[1,2]$ 上曲线在 $x$ 轴下方，$x\in[2,3]$ 上曲线在 $x$ 轴上方，
故所求区域为
$$D=\{(x,y):1\le x\le3,\ \min(0,x^2-2x)\le y\le\max(0,x^2-2x)\}.$$
其面积为 $\int_1^3|x^2-2x|\,dx$；绕 $y$ 轴旋转用圆柱壳法，
半径 $x$、高度 $|x^2-2x|$，体积为 $2\pi\int_1^3 x|x^2-2x|\,dx$。

`revolveY D` 是平面区域 $D$ 绕 $y$ 轴旋转所得的三维旋转体：
三维点采用类型 `ℝ × (ℝ × ℝ)`，第一坐标 `p.1` 为高度 $y$，
后两个坐标 `(p.2.1, p.2.2)` 为平面 $(x,z)$，其到旋转轴的距离为
$\sqrt{x^2+z^2}$。
-/

/-- 第 4 题中的曲线 $y=x^2-2x$。 -/
def curve4 (x : ℝ) : ℝ := x ^ 2 - 2 * x

/-- 第 4-1 题由 $y=x^2-2x$、$y=0$、$x=1$、$x=3$ 围成的区域。 -/
def region4 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 1 ≤ p.1 ∧ p.1 ≤ 3 ∧
    ((curve4 p.1 ≤ p.2 ∧ p.2 ≤ 0) ∨
      (0 ≤ p.2 ∧ p.2 ≤ curve4 p.1))}

/-- 平面区域 `D` 绕 $y$ 轴旋转得到的三维旋转体。 -/
def revolveY (D : Set (ℝ × ℝ)) : Set (ℝ × (ℝ × ℝ)) :=
  {p | (Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2), p.1) ∈ D}

end

end awesome_exams.ma117.final.y2022_fall.p4
