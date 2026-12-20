module

public import awesome_exams.ma117.final.y2020_fall.p8.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p8

open MeasureTheory Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2020 秋 期末 第 8 题（计算题）

原题面：计算下列积分：
- 8-1：$\int_{\pi/6}^{\pi/3}\csc^3x\,dx$；
- 8-2：$\int\sqrt{\frac{x}{x-2}}\,dx$，其中 $x>2$；
- 8-3：$\int_1^e\ln^3x\,dx$；
- 8-4：$\int_1^{+\infty}\frac{(x+2)\ln(x^2+1)}{x^3}\,dx$。

形式化口径与答案：
- 8-1：$\int_{\pi/6}^{\pi/3}\csc^3x\,dx
  =\sqrt3-\frac13-\frac12\ln(2-\sqrt3)-\frac14\ln3$；
- 8-2：不定积分通过原函数 `antideriv8_2` 的导数等于
  $\sqrt{x/(x-2)}$（$x>2$）来表达，通解另加任意常数 $C$；
- 8-3：$\int_1^e\ln^3x\,dx=6-2e$；
- 8-4：反常积分收敛，用 $\lim_{R\to+\infty}\int_1^R$ 的 Filter 极限形式表示，
  极限值为 $3\ln2+\frac\pi2$。
-/

/-- 第 8-1 题：$\int_{\pi/6}^{\pi/3}\csc^3x\,dx$ 的精确值。 -/
abbrev p8_1_stmt : Prop :=
  (∫ x in (Real.pi / 6)..(Real.pi / 3), integrand8_1 x) =
    Real.sqrt 3 - 1 / 3 - (1 / 2 : ℝ) * Real.log (2 - Real.sqrt 3) -
      (1 / 4 : ℝ) * Real.log 3

/-- 第 8-2 题：`antideriv8_2` 的导数为 $\sqrt{x/(x-2)}$（$x>2$）。 -/
abbrev p8_2_stmt : Prop :=
  ∀ x : ℝ, 2 < x →
    deriv antideriv8_2 x = Real.sqrt (x / (x - 2))

/-- 第 8-3 题：$\int_1^e\ln^3x\,dx=6-2e$。 -/
abbrev p8_3_stmt : Prop :=
  (∫ x in (1 : ℝ)..(Real.exp 1), (Real.log x) ^ 3) = 6 - 2 * Real.exp 1

/-- 第 8-4 题：反常积分 $\int_1^{+\infty}\frac{(x+2)\ln(x^2+1)}{x^3}\,dx
=3\ln2+\frac\pi2$（收敛并取该极限值）。 -/
abbrev p8_4_stmt : Prop :=
  Tendsto
    (fun R : ℝ => ∫ x in (1 : ℝ)..R, integrand8_4 x)
    atTop
    (𝓝 (3 * Real.log 2 + Real.pi / 2))

/-- 第 8 题总命题：8-1 至 8-4 的合取。 -/
abbrev p8_stmt : Prop :=
  p8_1_stmt ∧ p8_2_stmt ∧ p8_3_stmt ∧ p8_4_stmt

end

end awesome_exams.ma117.final.y2020_fall.p8
