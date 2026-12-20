module

public import awesome_exams.ma117.final.y2021_fall.p9.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p9

open Filter
open MeasureTheory
open scoped Topology

@[expose] public section

/-!
# MA117 2021 秋 期末 第 9 题（计算题）

原题面：计算下列积分：
- 9-1：$\int_{1/e}^{e}\dfrac{\ln^2x}{x}\,dx$；
- 9-2：$\int_1^{\sqrt2}\dfrac{1}{x^3\sqrt{x^2-1}}\,dx$；
- 9-3：$\int_1^{\infty}\dfrac{1}{x^6(x^5+4)}\,dx$；
- 9-4：$\int\dfrac{1}{(1+x+x^2)^2}\,dx$。

答案：
- 9-1：$\dfrac23$；
- 9-2：$\dfrac14+\dfrac{\pi}{8}$；
- 9-3：$\dfrac1{20}-\dfrac{\ln5}{80}$（反常积分，用
  `Tendsto ... atTop` 表示 $R\to+\infty$ 的截断积分极限）；
- 9-4：原函数为 `antideriv9_4`（加任意常数），断言其导数处处等于
  $\dfrac1{(1+x+x^2)^2}$。

`p9_stmt` 为四个小问的合取。
-/

/-- 第 9-1 题：$\int_{1/e}^{e}\frac{\ln^2x}{x}\,dx=\frac23$。 -/
abbrev p9_1_stmt : Prop :=
  (∫ x in (Real.exp (-1))..(Real.exp 1), integrand9_1 x) = (2 / 3 : ℝ)

/-- 第 9-2 题：$\int_1^{\sqrt2}\frac{dx}{x^3\sqrt{x^2-1}}
=\frac14+\frac{\pi}{8}$。 -/
abbrev p9_2_stmt : Prop :=
  (∫ x in (1 : ℝ)..Real.sqrt 2, integrand9_2 x) =
    1 / 4 + Real.pi / 8

/-- 第 9-3 题：反常积分
$\int_1^{\infty}\frac{dx}{x^6(x^5+4)}=\frac1{20}-\frac{\ln5}{80}$。 -/
abbrev p9_3_stmt : Prop :=
  Tendsto
    (fun R : ℝ => ∫ x in (1 : ℝ)..R, integrand9_3 x)
    atTop
    (𝓝 ((1 / 20 : ℝ) - Real.log 5 / 80))

/-- 第 9-4 题：`antideriv9_4` 是 $\dfrac1{(1+x+x^2)^2}$ 的一个原函数
（省略积分常数 $C$）。 -/
abbrev p9_4_stmt : Prop :=
  ∀ x : ℝ, HasDerivAt antideriv9_4 (integrand9_4 x) x

/-- 第 9 题总命题：9-1 至 9-4 的合取。 -/
abbrev p9_stmt : Prop :=
  p9_1_stmt ∧ p9_2_stmt ∧ p9_3_stmt ∧ p9_4_stmt

end

end awesome_exams.ma117.final.y2021_fall.p9
