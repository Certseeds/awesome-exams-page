module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2025_fall.p1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2025 秋 期末 第 1 题（计算题 1-1~1-6）

原题面：
- 1-1：求 $\lim\limits_{x \to 1^-} \frac{e^x - ex}{(\arccos x)^4}$；
- 1-2：求 $\int_0^{\pi/2} \sin^3 x \cos^2 x \, dx$；
- 1-3：求 $\int x^2 \ln x \, dx$；
- 1-4：求 $\int e^{2x}\sin 3x \, dx$；
- 1-5：求 $\int \frac{\sqrt{x-1}}{x} \, dx$；
- 1-6：求 $\int \frac{\arctan x}{(1-x)^2} \, dx$。

形式化约定：
- 极限采用 `Filter.Tendsto`；$x\to1^-$ 用左邻域 `𝓝[<] 1`。
- 不定积分按“验证原函数”编码为 `HasDerivAt`：
  1-3 定义域 $x>0$；1-5 定义域 $x>1$（完整原函数
  $2\sqrt{x-1}-2\arctan\sqrt{x-1}$ 在 $x\to1^+$ 时奇性相消，右导数存在且等于 $0$；
  这里仅在 $x>1$ 上陈述，以采用标准双侧 `HasDerivAt` 简化表述）；
  1-6 定义域 $x\neq1$。常数 $C$ 省略，因为只断言某一个原函数；
- 1-2 的定积分直接以 `∫ x in 0..π/2, sin^3 x * cos^2 x` 编码，结论为 `2/15`；
- 1-1 的结论为 `Real.exp 1 / 8`。
- `p1_stmt` 为六个小题结论的合取。
-/

/-- 1-1：$\lim_{x\to1^-}\frac{e^x - ex}{(\arccos x)^4}=\frac{e}{8}$。 -/
abbrev p1_1_stmt : Prop :=
  Tendsto
    (fun x : ℝ => (Real.exp x - Real.exp 1 * x) / (Real.arccos x) ^ 4)
    (𝓝[<] 1) (𝓝 (Real.exp 1 / 8))

/-- 1-2：$\int_0^{\pi/2} \sin^3 x \cos^2 x\,dx = \frac{2}{15}$。 -/
abbrev p1_2_stmt : Prop :=
  (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 3 * Real.cos x ^ 2) = 2 / 15

/-- 1-3：对 $x>0$，函数 $\frac{x^3}{3}\ln x - \frac{x^3}{9}$ 是
$x^2\ln x$ 的原函数。 -/
abbrev p1_3_stmt : Prop :=
  ∀ x : ℝ, 0 < x →
    HasDerivAt
      (fun t : ℝ => t ^ 3 / 3 * Real.log t - t ^ 3 / 9)
      (x ^ 2 * Real.log x) x

/-- 1-4：对一切实数 $x$，函数
$e^{2x}\frac{2\sin 3x - 3\cos 3x}{13}$ 是 $e^{2x}\sin 3x$ 的原函数。 -/
abbrev p1_4_stmt : Prop :=
  ∀ x : ℝ,
    HasDerivAt
      (fun t : ℝ => Real.exp (2 * t) * (2 * Real.sin (3 * t) - 3 * Real.cos (3 * t)) / 13)
      (Real.exp (2 * x) * Real.sin (3 * x)) x

/-- 1-5：对 $x>1$，函数
$2\sqrt{x-1} - 2\arctan\sqrt{x-1}$ 是 $\frac{\sqrt{x-1}}{x}$ 的原函数。 -/
abbrev p1_5_stmt : Prop :=
  ∀ x : ℝ, 1 < x →
    HasDerivAt
      (fun t : ℝ => 2 * Real.sqrt (t - 1) - 2 * Real.arctan (Real.sqrt (t - 1)))
      (Real.sqrt (x - 1) / x) x

/-- 1-6：对 $x\ne1$，函数
$\frac{\arctan x}{1-x} + \frac12\ln|1-x| - \frac14\ln(1+x^2) - \frac12\arctan x$
是 $\frac{\arctan x}{(1-x)^2}$ 的原函数。 -/
abbrev p1_6_stmt : Prop :=
  ∀ x : ℝ, x ≠ 1 →
    HasDerivAt
      (fun t : ℝ =>
        Real.arctan t / (1 - t) + 1 / 2 * Real.log |1 - t| -
          1 / 4 * Real.log (1 + t ^ 2) - 1 / 2 * Real.arctan t)
      (Real.arctan x / (1 - x) ^ 2) x

/-- 第 1 题：六个小题的结论同时成立。 -/
abbrev p1_stmt : Prop :=
  p1_1_stmt ∧ p1_2_stmt ∧ p1_3_stmt ∧ p1_4_stmt ∧ p1_5_stmt ∧ p1_6_stmt

end

end awesome_exams.ma101a.final.y2025_fall.p1
