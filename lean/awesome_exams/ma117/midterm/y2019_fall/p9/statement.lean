module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p9

@[expose] public section

open MeasureTheory

/-!
# 2019 秋 MA117 期中 第九大题

题面：设 $F(x)=\int_{2019}^{x^2}\cos(2t^2)\,dt$，求 $F(x)$ 在 $[-1,1]$ 上的所有临界点。

计算：由微积分基本定理与链式法则，
$$F'(x)=2x\cos(2x^4).$$
故 $F'(x)=0$ 当且仅当 $x=0$ 或 $\cos(2x^4)=0$（即 $2x^4=\frac\pi2+k\pi$，$k\in\mathbb Z$）。
在 $[-1,1]$ 上有 $0 \le 2x^4 \le 2$，而 $\frac\pi2 \in (0,2]$，下一根 $\frac{3\pi}{2}>2$，
故余弦零点条件在 $[-1,1]$ 上等价于 $2x^4=\frac\pi2$，即 $x^4=\frac\pi4$。
临界点集合为 $\{0,\,(\pi/4)^{1/4},\,-(\pi/4)^{1/4}\}$，
其中 $(\pi/4)^{1/4}=\sqrt{\sqrt{\pi/4}}\approx 0.9414\in[-1,1]$。
-/

/-- 题面中的变上限积分函数 `F9(x) = ∫_{2019}^{x²} cos(2t²) dt`。 -/
noncomputable def F9 (x : ℝ) : ℝ :=
  ∫ t in (2019 : ℝ)..(x ^ 2), Real.cos (2 * t ^ 2)

/-- 第 9 题命题：在 `[-1, 1]` 上 `deriv F9 x = 0` 当且仅当 `x = 0` 或 `x⁴ = π/4`
（即临界点恰为 `0`、`√(√(π/4))` 与 `-√(√(π/4))`）。 -/
abbrev p9_stmt : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 1,
    deriv F9 x = 0 ↔ (x = 0 ∨ x ^ 4 = Real.pi / 4)

end

end awesome_exams.ma117.midterm.y2019_fall.p9
