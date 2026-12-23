module

public import awesome_exams.ma117.final.y2022_fall.p4.defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p4

open MeasureTheory

@[expose] public section

/-!
# MA117 2022 秋 期末 第 4 题（计算题）

原题面：
- 4-1：求由曲线 $y=x^2-2x$、$y=0$、$x=1$、$x=3$ 围成的区域的面积；
- 4-2：求 4-1 中区域绕 $y$ 轴旋转所得旋转体的体积。

区域 $D$ 见 `defs.lean` 的 `region4`。本文件直接用测度语言陈述两问：
- 4-1：二维区域 `region4` 的二维 Lebesgue 体积测度
  `volume region4 = ENNReal.ofReal 2`（即面积为 $2$）。
- 4-2：三维几何旋转体 `revolveY region4` 的三维 Lebesgue 体积测度
  `volume (revolveY region4) = ENNReal.ofReal (9 * Real.pi)`（即体积为 $9\pi$）。

4-1 计算：
$$\int_1^2(2x-x^2)\,dx+\int_2^3(x^2-2x)\,dx=\frac23+\frac43=2.$$

4-2 计算（水平垫圈法核对）：
高度 $y\in[-1,0]$ 时截面为内径 $1$、外径 $1+\sqrt{1+y}$ 的圆环；
高度 $y\in[0,3]$ 时截面为内径 $1+\sqrt{1+y}$、外径 $3$ 的圆环。
故
$$V=\pi\int_{-1}^0(2\sqrt{1+y}+1+y)\,dy
 +\pi\int_0^3(7-y-2\sqrt{1+y})\,dy
 =\frac{11\pi}{6}+\frac{43\pi}{6}=9\pi.$$
-/

/-- 第 4-1 题：区域 `region4` 的二维 Lebesgue 体积（面积）为 2。 -/
abbrev p4_1_stmt : Prop :=
  MeasureTheory.volume region4 = ENNReal.ofReal 2

/-- 第 4-2 题：区域 `region4` 绕 $y$ 轴旋转所得三维旋转体的三维 Lebesgue 体积为 $9\pi$。 -/
abbrev p4_2_stmt : Prop :=
  MeasureTheory.volume (revolveY region4) = ENNReal.ofReal (9 * Real.pi)

/-- 第 4 题总命题：4-1 与 4-2 的合取。 -/
abbrev p4_stmt : Prop :=
  p4_1_stmt ∧ p4_2_stmt

end

end awesome_exams.ma117.final.y2022_fall.p4
