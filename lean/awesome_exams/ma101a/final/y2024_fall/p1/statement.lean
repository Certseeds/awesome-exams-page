module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2024_fall.p1

open Filter
open scoped Topology BigOperators

@[expose] public section

/-!
# MA101a 2024 秋 期末 第 1 题（计算题 1-1 ~ 1-6）

原题面（一、计算题，1-5 每小题 5 分，第 6 题 12 分，共 42 分）：

- 1-1：求不定积分 $\displaystyle \int \frac{dx}{e^x + e^{-x}}$；
- 1-2：求不定积分
  $\displaystyle \int \frac{2x^3 + 3x}{(x-1)^2(x^2 + 2x + 2)} dx$；
- 1-3：求定积分 $\displaystyle \int_0^2 (2-x)\sqrt{4x - x^2}\, dx$；
- 1-4：求极限
  $\displaystyle \lim \limits_{x \to +\infty}
  \frac{(1 + \frac{1}{x} + \frac{2}{x^2})^{x^2}}{e^x}$；
- 1-5：求极限
  $\displaystyle \lim \limits_{n \to +\infty}
  \frac{1}{n}\left(e^{\frac{1}{n}} + e^{\frac{2}{n}} +
    \cdots + e^{\frac{n}{n}}\right)$；
- 1-6：求定积分 $\displaystyle \int_0^{\frac{\pi}{4}} \frac{\sin^3 x}{\cos^4 x} dx$
  和 $\displaystyle \int_0^{\frac{\pi}{4}} \frac{\sin^4 x}{\cos^6 x} dx$。

形式化约定与关键编码选择：

- “求不定积分”编码为验证所给原函数的导函数等于被积函数，
  用 `HasDerivAt` 表示；不定积分常数省略不影响结论。
- 1-1：$\int \frac{dx}{e^x+e^{-x}}=\arctan(e^x)+C$。命题验证
  `fun y => Real.arctan (Real.exp y)` 在任意 $x$ 处的导数为
  `1 / (Real.exp x + Real.exp (-x))`。
- 1-2：原函数取
  $\ln|x-1|-\frac{1}{x-1}+\frac12\ln(x^2+2x+2)-\arctan(x+1)$。
  Mathlib 的 `Real.log` 在非零实数上满足 $\log x=\ln|x|$，故直接写
  `Real.log (y - 1)`；定义域为 $x\ne1$。命题验证其导数等于
  `(2 * x ^ 3 + 3 * x) / ((x - 1) ^ 2 * (x ^ 2 + 2 * x + 2))`。
  注意 $x^2+2x+2=(x+1)^2+1>0$。
- 1-3：编码为区间积分
  `∫ x in (0 : ℝ)..2, (2 - x) * Real.sqrt (4 * x - x ^ 2) = 8 / 3`。
- 1-4：底数用实数幂 `Real.rpow`；极限为 `Real.exp (3 / 2)`。
- 1-5：用 `Finset.Icc 1 n` 表示 $\sum_{k=1}^n$；`n = 0` 时为空和，
  不影响 `atTop` 极限；极限值为 `Real.exp 1 - 1`。
- 1-6：两个定积分编码为合取；第一个值为 `(2 - Real.sqrt 2) / 3`，
  第二个值为 `1 / 5`。
- `p1_stmt` 为六个小题结论的合取。
-/

/-- 1-1：$\displaystyle \int \frac{dx}{e^x + e^{-x}} = \arctan(e^x) + C$，
即 `Real.arctan (Real.exp x)` 的导数为 `1 / (Real.exp x + Real.exp (-x))`。 -/
abbrev p1_1_stmt : Prop :=
  ∀ x : ℝ,
    HasDerivAt (fun y : ℝ => Real.arctan (Real.exp y))
      (1 / (Real.exp x + Real.exp (-x))) x

/-- 1-2：
$\displaystyle \int \frac{2x^3 + 3x}{(x-1)^2(x^2 + 2x + 2)} dx
= \ln|x-1| - \frac{1}{x-1} + \frac12\ln(x^2+2x+2) - \arctan(x+1) + C$
（对 $x\ne1$）。 -/
abbrev p1_2_stmt : Prop :=
  ∀ x : ℝ, x ≠ 1 →
    HasDerivAt
      (fun y : ℝ =>
        Real.log (y - 1) - 1 / (y - 1) +
          (1 / 2) * Real.log (y ^ 2 + 2 * y + 2) - Real.arctan (y + 1))
      ((2 * x ^ 3 + 3 * x) / ((x - 1) ^ 2 * (x ^ 2 + 2 * x + 2))) x

/-- 1-3：$\displaystyle \int_0^2 (2-x)\sqrt{4x - x^2}\, dx = \frac{8}{3}$。 -/
abbrev p1_3_stmt : Prop :=
  (∫ x in (0 : ℝ)..(2 : ℝ), (2 - x) * Real.sqrt (4 * x - x ^ 2)) = 8 / 3

/-- 1-4：
$\displaystyle \lim \limits_{x \to +\infty}
\frac{(1 + \frac{1}{x} + \frac{2}{x^2})^{x^2}}{e^x} = e^{3/2}$。 -/
abbrev p1_4_stmt : Prop :=
  Tendsto
    (fun x : ℝ => Real.rpow (1 + 1 / x + 2 / x ^ 2) (x ^ 2) / Real.exp x)
    atTop (𝓝 (Real.exp (3 / 2)))

/-- 1-5：
$\displaystyle \lim \limits_{n \to +\infty}
\frac{1}{n}\sum_{k=1}^n e^{k/n} = e - 1$。 -/
abbrev p1_5_stmt : Prop :=
  Tendsto
    (fun n : ℕ =>
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, Real.exp ((k : ℝ) / (n : ℝ)))
    atTop (𝓝 (Real.exp 1 - 1))

/-- 1-6：
$\displaystyle \int_0^{\frac{\pi}{4}} \frac{\sin^3 x}{\cos^4 x} dx
= \frac{2-\sqrt2}{3}$ 且
$\displaystyle \int_0^{\frac{\pi}{4}} \frac{\sin^4 x}{\cos^6 x} dx = \frac15$。 -/
abbrev p1_6_stmt : Prop :=
  (∫ x in (0 : ℝ)..(Real.pi / 4), Real.sin x ^ 3 / Real.cos x ^ 4) =
      (2 - Real.sqrt 2) / 3 ∧
    (∫ x in (0 : ℝ)..(Real.pi / 4), Real.sin x ^ 4 / Real.cos x ^ 6) = 1 / 5

/-- 第 1 题：六个小题的结论同时成立。 -/
abbrev p1_stmt : Prop :=
  p1_1_stmt ∧ p1_2_stmt ∧ p1_3_stmt ∧ p1_4_stmt ∧ p1_5_stmt ∧ p1_6_stmt

end

end awesome_exams.ma101a.final.y2024_fall.p1
