module

public import awesome_exams.ma117.final.y2022_fall.p4.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p4

open MeasureTheory

@[expose] public section

/-!
# MA117 2022 秋 期末 第 4 题（计算题）

原题面：
- 4-1：求由曲线 $y=x^2-2x$、$y=0$、$x=1$、$x=3$ 围成的区域的面积；
- 4-2：求 4-1 中区域绕 $y$ 轴旋转所得旋转体的体积。

区域 $D$ 见 `defs.lean` 的 `region4`。

4-1 计算：
$$\int_1^2(2x-x^2)\,dx+\int_2^3(x^2-2x)\,dx
  =\left[x^2-\frac{x^3}3\right]_1^2
   +\left[\frac{x^3}3-x^2\right]_2^3
  =\frac23+\frac43=2.$$
故面积写成 $\int_1^3|x^2-2x|\,dx=2$。

4-2 计算（绕 $y$ 轴，圆柱壳法）：
区域上竖条在距 $y$ 轴距离（半径）$x$ 处的高度为 $|x^2-2x|$，故
$$V=2\pi\int_1^3 x|x^2-2x|\,dx.$$
其中
$\int_1^2 x(2x-x^2)\,dx=\frac{11}{12}$，
$\int_2^3 x(x^2-2x)\,dx=\frac{43}{12}$，
两者之和为 $\frac{54}{12}=\frac92$，所以 $V=2\pi\cdot\frac92=9\pi$。
（也可用水平薄片/垫圈法核对：左叶 $y\in[-1,0]$ 与右叶 $y\in[0,3]$ 分别积分，
总和同为 $9\pi$。）
-/

/-- 第 4-1 题：区域 `region4` 由 $1\le x\le 3$ 与
$\min(0,x^2-2x)\le y\le\max(0,x^2-2x)$ 刻画，竖直截面高度为
$|x^2-2x|$，且面积为 2。 -/
abbrev p4_1_stmt : Prop :=
  (∀ x y : ℝ, (x, y) ∈ region4 ↔
    1 ≤ x ∧ x ≤ 3 ∧ min 0 (curve4 x) ≤ y ∧ y ≤ max 0 (curve4 x)) ∧
  (∀ x : ℝ, max 0 (curve4 x) - min 0 (curve4 x) = |curve4 x|) ∧
  (∫ x in (1 : ℝ)..3, |curve4 x|) = 2

/-- 第 4-2 题：区域 $D$ 绕 $y$ 轴旋转所得旋转体体积为 $9\pi$
（圆柱壳公式 $2\pi\int_1^3 x|x^2-2x|\,dx$）。 -/
abbrev p4_2_stmt : Prop :=
  2 * Real.pi * (∫ x in (1 : ℝ)..3, x * |curve4 x|) = 9 * Real.pi

/-- 第 4 题总命题：4-1 与 4-2 的合取。 -/
abbrev p4_stmt : Prop :=
  p4_1_stmt ∧ p4_2_stmt

end

end awesome_exams.ma117.final.y2022_fall.p4
