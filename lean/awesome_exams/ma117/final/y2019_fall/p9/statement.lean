module

public import awesome_exams.ma117.final.y2019_fall.p9.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p9

@[expose] public section

/-!
# 第 9 题（积分计算）

四个小问的精确结论见下。原题中 (1)(2) 为不定积分，
用指定原函数的 `HasDerivAt` 表达；(3)(4) 为定积分，
用 `intervalIntegral` 表达。
-/

/-- 第 9(1) 题命题：`antideriv9_1` 在 $\mathbb{R}$ 上是
$\frac{1}{\sqrt{1+e^x}}$ 的原函数。 -/
abbrev p9_1_stmt : Prop :=
  ∀ x : ℝ,
    HasDerivAt antideriv9_1 (1 / Real.sqrt (1 + Real.exp x)) x

/-- 第 9(2) 题命题：`antideriv9_2` 在 $x\ne1$ 时是
$\frac{3x+6}{(x-1)^2(x^2+x+1)}$ 的原函数。 -/
abbrev p9_2_stmt : Prop :=
  ∀ x : ℝ, x ≠ 1 →
    HasDerivAt antideriv9_2
      ((3 * x + 6) / ((x - 1) ^ 2 * (x ^ 2 + x + 1))) x

/-- 第 9(3) 题命题：
$\int_{\pi/6}^{\pi/3}\tan^2x\sec x\,dx
=\sqrt3-\frac13-\frac12\ln(2+\sqrt3)+\frac14\ln3$。 -/
abbrev p9_3_stmt : Prop :=
  (∫ x in (Real.pi / 6)..(Real.pi / 3),
      Real.tan x ^ 2 / Real.cos x) =
    Real.sqrt 3 - 1 / 3 - (1 / 2) * Real.log (2 + Real.sqrt 3) +
      (1 / 4) * Real.log 3

/-- 第 9(4) 题命题：
$\int_{1/2}^{3/2}\frac{dx}{\sqrt{|x-x^2|}}
=\frac{\pi}{2}+\ln(2+\sqrt3)$。 -/
abbrev p9_4_stmt : Prop :=
  (∫ x in (1 / 2 : ℝ)..(3 / 2 : ℝ), 1 / Real.sqrt (|x - x ^ 2|)) =
    Real.pi / 2 + Real.log (2 + Real.sqrt 3)

/-- 第 9 题：四个小问的结论同时成立。 -/
abbrev p9_stmt : Prop :=
  p9_1_stmt ∧ p9_2_stmt ∧ p9_3_stmt ∧ p9_4_stmt

end

end awesome_exams.ma117.final.y2019_fall.p9
