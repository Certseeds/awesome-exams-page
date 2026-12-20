module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p1_4

@[expose] public section

/-!
# MA117 2022 秋 期末 第 1-4 题（选择题）的给定对象

原题面：下列哪个反常积分发散？
(A) $\int_{-1}^{1}\ln|x|\,dx$，
(B) $\int_0^1\frac{e^x}{\sqrt{1-x}}\,dx$，
(C) $\int_0^{+\infty}\frac{1}{x^2}\,dx$，
(D) $\int_e^{+\infty}\frac{1}{x\ln^2x}\,dx$。

各选项分析：
- (A) 偶函数对称性给出 $\int_{-1}^1\ln|x|\,dx=2\int_0^1\ln x\,dx=-2$，
  反常积分收敛。
- (B) $x\to1^-$ 时 $\frac{e^x}{\sqrt{1-x}}\sim\frac{e}{\sqrt{1-x}}$，
  $\int_0^1(1-x)^{-1/2}dx=2$ 收敛，故 (B) 收敛。
- (C) 在 $x\to0^+$ 处 $\int_\varepsilon^1 x^{-2}dx=\frac1\varepsilon-1\to+\infty$，
  故在 $(0,+\infty)$ 上不可积，原反常积分发散（虽然 $x\to+\infty$ 部分收敛）。
- (D) 令 $u=\ln x$，则
  $\int_e^M\frac{dx}{x\ln^2x}=\int_1^{\ln M}\frac{du}{u^2}=1-\frac1{\ln M}\to1$，
  故 (D) 收敛。

正确选项：(C)。
-/

/-- 选项 (A) 的被积函数 $\ln|x|$。 -/
noncomputable def integrand1_4A (x : ℝ) : ℝ := Real.log |x|

/-- 选项 (B) 的被积函数 $\dfrac{e^x}{\sqrt{1-x}}$。 -/
noncomputable def integrand1_4B (x : ℝ) : ℝ :=
  Real.exp x / Real.sqrt (1 - x)

/-- 选项 (C) 的被积函数 $\dfrac{1}{x^2}$。 -/
noncomputable def integrand1_4C (x : ℝ) : ℝ := 1 / x ^ 2

/-- 选项 (D) 的被积函数 $\dfrac{1}{x\ln^2x}$。 -/
noncomputable def integrand1_4D (x : ℝ) : ℝ :=
  1 / (x * (Real.log x) ^ 2)

end

end awesome_exams.ma117.final.y2022_fall.p1_4
