module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p3_3

open Filter MeasureTheory
open scoped Topology Interval

@[expose] public section

/-!
# MA117 2018 秋 期末 选择题 3-3 的给定对象

题面四个选项中的反常积分分别为：
- (A) $\int_0^{+\infty}\dfrac{1}{\sqrt{1+x}}\,dx$；
- (B) $\int_1^{+\infty}\dfrac{\ln x}{x+x^2}\,dx$；
- (C) $\int_0^1\dfrac{1}{\sqrt{x}\sin x}\,dx$；
- (D) $\int_1^2\dfrac{1}{x(\ln x)^2}\,dx$。

这里定义：
- 上限为 $+\infty$ 的反常积分收敛谓词 `ImproperConvergesAtTop g a`（部分积分
  $\int_a^r g(x)\,dx$ 当 $r\to+\infty$ 时有有限实数极限）；
- 瑕点在左端点 $a^+$ 的反常积分收敛谓词 `ImproperConvergesAtRight g a b`（部分积分
  $\int_\varepsilon^b g(x)\,dx$ 当 $\varepsilon\to a^+$ 时有有限实数极限）。
-/

/-- 选项 (A) 的被积函数 $\dfrac{1}{\sqrt{1+x}}$。 -/
noncomputable def integrandA (x : ℝ) : ℝ :=
  1 / Real.sqrt (1 + x)

/-- 选项 (B) 的被积函数 $\dfrac{\ln x}{x+x^2}$。 -/
noncomputable def integrandB (x : ℝ) : ℝ :=
  Real.log x / (x + x ^ 2)

/-- 选项 (C) 的被积函数 $\dfrac{1}{\sqrt{x}\sin x}$。 -/
noncomputable def integrandC (x : ℝ) : ℝ :=
  1 / (Real.sqrt x * Real.sin x)

/-- 选项 (D) 的被积函数 $\dfrac{1}{x(\ln x)^2}$。 -/
noncomputable def integrandD (x : ℝ) : ℝ :=
  1 / (x * (Real.log x) ^ 2)

/-- 反常积分 $\int_a^{+\infty}g(x)\,dx$ 收敛：存在有限实数 $L$ 使
$\int_a^r g(x)\,dx\to L$（$r\to+\infty$）。 -/
def ImproperConvergesAtTop (g : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ L : ℝ, Tendsto (fun r : ℝ => ∫ x in a..r, g x) atTop (𝓝 L)

/-- 左端点反常积分 $\int_a^b g(x)\,dx$（瑕点在 $a^+$）收敛：存在有限实数 $L$ 使
$\int_\varepsilon^b g(x)\,dx\to L$（$\varepsilon\to a^+$）。 -/
def ImproperConvergesAtRight (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ L : ℝ, Tendsto (fun ε : ℝ => ∫ x in ε..b, g x) (𝓝[>] a) (𝓝 L)

end

end awesome_exams.ma117.final.y2018_fall.p3_3
