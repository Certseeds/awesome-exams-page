module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p5

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 5 题（计算题 5-1~5-3）

- 5-1：求 $\int_0^{\ln 2}\frac{e^x}{e^{2x}+1}\,dx=\arctan 2-\frac{\pi}{4}$；
- 5-2：求 $\int_0^1(1-x^2)^{3/2}\,dx=\frac{3\pi}{16}$；
- 5-3：求 $\int_1^2\frac{\ln(x+1)}{x^3}\,dx
  =\frac{3\ln 3}{8}-\frac{\ln 2}{2}+\frac14$。

形式化约定：
- 定积分使用 `intervalIntegral` 记号 `∫ x in a..b, ...`；
- 实数幂 $(1-x^2)^{3/2}$ 用实指数幂（`Real.rpow`，记作 `^ (3 / 2 : ℝ)`）；
- 自然对数为 `Real.log`，反正切为 `Real.arctan`，$\pi$ 为 `Real.pi`。
-/

/-- 5-1：$\int_0^{\ln 2}\frac{e^x}{e^{2x}+1}\,dx=\arctan 2-\frac{\pi}{4}$。 -/
abbrev p5_1_stmt : Prop :=
  (∫ x in (0 : ℝ)..(Real.log 2), Real.exp x / (Real.exp (2 * x) + 1))
    = Real.arctan 2 - Real.pi / 4

/-- 5-2：$\int_0^1(1-x^2)^{3/2}\,dx=\frac{3\pi}{16}$。 -/
abbrev p5_2_stmt : Prop :=
  (∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ (3 / 2 : ℝ)) = 3 * Real.pi / 16

/-- 5-3：$\int_1^2\frac{\ln(x+1)}{x^3}\,dx
=\frac{3\ln 3}{8}-\frac{\ln 2}{2}+\frac14$。 -/
abbrev p5_3_stmt : Prop :=
  (∫ x in (1 : ℝ)..2, Real.log (x + 1) / x ^ 3)
    = 3 * Real.log 3 / 8 - Real.log 2 / 2 + 1 / 4

/-- 第 5 题：三个小题结论的合取。 -/
abbrev p5_stmt : Prop := p5_1_stmt ∧ p5_2_stmt ∧ p5_3_stmt

end

end awesome_exams.ma101a.final.y2020_fall.p5
