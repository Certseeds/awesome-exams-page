module

public import awesome_exams.ma117.final.y2015_fall.p3.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p3

open MeasureTheory

@[expose] public section

/-!
# MA117 2015 秋 期末 第 3 题（计算题）

原题面：求曲线 $y=2\sqrt{x}$、$y=2x^2$ 所围成的图形的面积，以及该图形绕
$y$ 轴旋转形成的旋转体的体积。

计算：
- 两曲线交点为 $x=0$ 与 $x=1$（$2\sqrt{x}=2x^2\iff x=0$ 或 $x=1$）；
  在 $(0,1)$ 上 $2\sqrt{x}>2x^2$；
- 面积
  $$\int_0^1\bigl(2\sqrt{x}-2x^2\bigr)\,dx
    =2\cdot\frac23-2\cdot\frac13=\frac23;$$
- 绕 $y$ 轴旋转用柱壳法：
  $$V=2\pi\int_0^1 x\bigl(2\sqrt{x}-2x^2\bigr)\,dx
      =2\pi\cdot 2\int_0^1\bigl(x^{3/2}-x^3\bigr)\,dx
      =4\pi\left(\frac25-\frac14\right)
      =\frac{3\pi}{5}.$$

形式化约定：
- 两曲线定义在 `defs.lean` 的 `curveUpper3`、`curveLower3`；
- `p3_region_stmt` 刻画两曲线在 $x\ge 0$ 上的交点（$x=0$ 与 $x=1$）及在 $[0,1]$ 上的
  上下界关系（$2x^2 \le 2\sqrt{x}$）；
- 面积与体积分别用 `p3_1_stmt`、`p3_2_stmt` 陈述，均为区间积分等式；
- 体积采用柱壳积分 `2 * Real.pi * ∫ x in 0..1, x * (curveUpper3 x - curveLower3 x)`；
- `p3_stmt` 为区域刻画、面积与体积的合取。
-/

/-- 第 3 题（区域刻画）：对 $x\ge 0$，两曲线交点恰为 $x=0$ 与 $x=1$，且在
$[0,1]$ 上 $2x^2\le 2\sqrt{x}$。 -/
abbrev p3_region_stmt : Prop :=
  (∀ x : ℝ, 0 ≤ x → (curveUpper3 x = curveLower3 x ↔ x = 0 ∨ x = 1)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, curveLower3 x ≤ curveUpper3 x)

/-- 第 3 题（面积）：曲线 $y=2\sqrt{x}$ 与 $y=2x^2$ 所围成的面积为
$\displaystyle\int_0^1(2\sqrt{x}-2x^2)\,dx=\frac23$。 -/
abbrev p3_1_stmt : Prop :=
  (∫ x in (0 : ℝ)..1, (curveUpper3 x - curveLower3 x)) = 2 / 3

/-- 第 3 题（体积）：该图形绕 $y$ 轴旋转所得旋转体的体积为
$\displaystyle 2\pi\int_0^1 x(2\sqrt{x}-2x^2)\,dx=\frac{3\pi}{5}$。 -/
abbrev p3_2_stmt : Prop :=
  (2 * Real.pi * ∫ x in (0 : ℝ)..1, x * (curveUpper3 x - curveLower3 x))
    = 3 * Real.pi / 5

/-- 第 3 题：区域交点与上下界关系、面积、体积的合取。 -/
abbrev p3_stmt : Prop :=
  p3_region_stmt ∧ p3_1_stmt ∧ p3_2_stmt

end

end awesome_exams.ma117.final.y2015_fall.p3
