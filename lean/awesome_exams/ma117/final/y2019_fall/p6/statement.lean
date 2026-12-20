module

public import awesome_exams.ma117.final.y2019_fall.p6.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p6

@[expose] public section

/-!
# 第 6 题

题面：求星形线 $x^{2/3}+y^{2/3}=1$ 绕 $x$ 轴旋转所得曲面的面积。
上半支 $y(x)=(1-|x|^{2/3})^{3/2}$ 在 $[-1,1]$ 上满足隐式方程
$|x|^{2/3}+|y(x)|^{2/3}=1$，绕 $x$ 轴旋转的完整区间曲面面积为
$2\pi\int_{-1}^1 y(x)\sqrt{1+(y'(x))^2}\,dx = 12\pi/5$。
-/

/-- 第 6 题命题：`astroidY` 在 $[-1,1]$ 上满足星形线方程 $|x|^{2/3}+|y|^{2/3}=1$，
且绕 $x$ 轴旋转的曲面面积 $2\pi\int_{-1}^1 y(x)\sqrt{1+(y'(x))^2}\,dx$ 为 $\frac{12\pi}{5}$。 -/
abbrev p6_stmt : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 1,
    |x| ^ ((2 : ℝ) / 3) + |astroidY x| ^ ((2 : ℝ) / 3) = 1) ∧
  (2 * Real.pi * ∫ x in (-1 : ℝ)..(1 : ℝ),
      astroidY x * Real.sqrt (1 + (deriv astroidY x) ^ 2)) =
    12 * Real.pi / 5

end

end awesome_exams.ma117.final.y2019_fall.p6
