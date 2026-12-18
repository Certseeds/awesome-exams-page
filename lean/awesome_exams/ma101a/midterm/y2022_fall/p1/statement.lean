module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2022_fall.p1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2022 秋 期中 第 1 题（求极限，1-1~1-6）

原题面：求下面极限，并写出计算过程。
- 1-1：$\lim_{n\to\infty}\frac{9n^3-2n+32}{2n^3-n^2-1}$；
- 1-2：$\lim_{x\to0}\frac{\sqrt{a+x}-\sqrt{a-x}}{x}$，$a>0$ 为常数；
- 1-3：$\lim_{x\to0}\frac{x}{\sin(5(x+\pi))}$；
- 1-4：$\lim_{x\to+\infty}x(\ln(x+1)-\ln x)$；
- 1-5：$\lim_{n\to\infty}\frac{n\cos n}{n^2+1}$；
- 1-6：$\lim_{x\to1}\frac{x^{30}-2x^{15}+1}{x^{30}-3x^{10}+2}$。

形式化约定：
- 数列极限用 `atTop`（`n : ℕ`，公式中把 `n` 转为 `(n:ℝ)`）；函数在有限点的极限用
  `𝓝[≠]` 去心邻域（1-2、1-3 在 0 处分母为 0；1-6 在 1 处分母为 0；Lean 中 `0/0=0`，
  不能直接用 `𝓝`）；1-4 用 `atTop`（$x\to+\infty$）。
- 1-2 带前提 `∀ a : ℝ, 0 < a → ...`，极限值 `1 / Real.sqrt a`；`Real.sqrt` 为实平方根。
- 1-3 中 `Real.sin`、`Real.pi`；1-5 中 `Real.cos`；1-4 中 `Real.log` 为自然对数。
- 极限值：1-1 `9/2`；1-2 `1/Real.sqrt a`；1-3 `-1/5`；1-4 `1`；1-5 `0`；1-6 `3/4`。
- `p1_stmt` 为六个命题的合取。
-/

/-- 1-1：$\lim_{n\to\infty}(9n^3-2n+32)/(2n^3-n^2-1)=9/2$。 -/
abbrev p1_1_stmt : Prop :=
  Tendsto
    (fun n : ℕ => (9 * (n : ℝ) ^ 3 - 2 * (n : ℝ) + 32) /
      (2 * (n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 1))
    atTop (𝓝 (9 / 2))

/-- 1-2：对 $a>0$，$\lim_{x\to0}(\sqrt{a+x}-\sqrt{a-x})/x=1/\sqrt a$。 -/
abbrev p1_2_stmt : Prop :=
  ∀ a : ℝ, 0 < a →
    Tendsto (fun x : ℝ => (Real.sqrt (a + x) - Real.sqrt (a - x)) / x)
      (𝓝[≠] 0) (𝓝 (1 / Real.sqrt a))

/-- 1-3：$\lim_{x\to0}x/\sin(5(x+\pi))=-1/5$。 -/
abbrev p1_3_stmt : Prop :=
  Tendsto (fun x : ℝ => x / Real.sin (5 * (x + Real.pi)))
    (𝓝[≠] 0) (𝓝 (-1 / 5))

/-- 1-4：$\lim_{x\to+\infty}x(\ln(x+1)-\ln x)=1$。 -/
abbrev p1_4_stmt : Prop :=
  Tendsto (fun x : ℝ => x * (Real.log (x + 1) - Real.log x)) atTop (𝓝 1)

/-- 1-5：$\lim_{n\to\infty}n\cos n/(n^2+1)=0$。 -/
abbrev p1_5_stmt : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * Real.cos (n : ℝ) / ((n : ℝ) ^ 2 + 1)) atTop (𝓝 0)

/-- 1-6：$\lim_{x\to1}(x^{30}-2x^{15}+1)/(x^{30}-3x^{10}+2)=3/4$。 -/
abbrev p1_6_stmt : Prop :=
  Tendsto
    (fun x : ℝ => (x ^ 30 - 2 * x ^ 15 + 1) / (x ^ 30 - 3 * x ^ 10 + 2))
    (𝓝[≠] 1) (𝓝 (3 / 4))

/-- 第 1 题：六个极限结论同时成立。 -/
abbrev p1_stmt : Prop :=
  p1_1_stmt ∧ p1_2_stmt ∧ p1_3_stmt ∧ p1_4_stmt ∧ p1_5_stmt ∧ p1_6_stmt

end

end awesome_exams.ma101a.midterm.y2022_fall.p1
