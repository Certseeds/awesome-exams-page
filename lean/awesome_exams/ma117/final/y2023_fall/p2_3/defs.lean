module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p2_3

@[expose] public section

/-!
# MA117 2023 秋 期末 填空题 2-3 的给定对象

题面曲线 $y=a^x$（$a\ne1$）。要使 $a^x$ 为实数指数函数，按通常约定取
$a>0$；曲线记为 `curve2_3 a x = Real.rpow a x`。

过原点的直线 $y=mx$ 与曲线在 $x_0$ 处相切，等价于
- 曲线在 $x_0$ 处可导且导数为 $m$：`HasDerivAt (curve2_3 a) m x₀`；
- 切点 $(x_0,a^{x_0})$ 在直线 $y=mx$ 上：$a^{x_0}=m x_0$。
-/

/-- 第 2-3 题曲线 $y=a^x$（按 `Real.rpow` 理解实指数）。 -/
noncomputable def curve2_3 (a x : ℝ) : ℝ :=
  Real.rpow a x

/-- 过原点的直线 $y=mx$ 与曲线 `curve2_3 a` 相切。 -/
def HasOriginTangent2_3 (a m : ℝ) : Prop :=
  ∃ x₀ : ℝ,
    HasDerivAt (curve2_3 a) m x₀ ∧ curve2_3 a x₀ = m * x₀

end

end awesome_exams.ma117.final.y2023_fall.p2_3
