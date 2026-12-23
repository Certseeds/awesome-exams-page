module

public import awesome_exams.ma101a.midterm.y2023_fall.p1.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2023_fall.p1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2023 秋 期中 第 1 题（计算题 1-1~1-7）

原题面：计算下列极限与导数。
- 1-1：$\lim_{x\to64}\frac{\sqrt{x}-8}{\sqrt[3]{x}-4}$；
- 1-2：$\lim_{n\to\infty}(\tan\frac1n+\cos\frac1n)^n$；
- 1-3：$\lim_{x\to+\infty}(\sqrt[3]{x+1}-\sqrt[3]{x-1})$；
- 1-4：$\lim_{x\to0}\frac{(2^x-1)\tan x+2\sin^2x}{x^2}$；
- 1-5：设 $f(x)=\lim_{n\to\infty}(1+\frac{|x|}{n})^{n/x}$，求
  $\lim_{x\to0^+}f(x)$ 与 $\lim_{x\to0^-}f(x)$；
- 1-6：设 $f(x)=(x+1)^{x+2}$，求 $f'(1)$；
- 1-7：设 $f(x)=\arctan\frac{x}{1-x}$，求 $f'(x)$。

形式化约定：
- 极限均用 `Filter.Tendsto`。数列极限 $n\to\infty$ 用 `atTop`（$n:\mathbb{N}$，
  公式中把 `n` 转为 `(n:ℝ)`）；$x\to+\infty$ 用 `atTop`（$x:\mathbb{R}$）。
- 1-1 在 $x=64$ 处分母为 $0$，故用去心邻域 `𝓝[≠] 64`；1-4 在 $x=0$ 处分母为 $0$，
  故用 `𝓝[≠] 0`；1-3 中 $x\to+\infty$ 用 `atTop`。
- 实数平方根为 `Real.sqrt`；$x^{1/3}$、$2^x$、$(x+1)^{x+2}$ 用 `Real.rpow`；
  三角函数为 `Real.sin`、`Real.tan`、`Real.cos`、`Real.arctan`；自然对数为
  `Real.log`；指数为 `Real.exp`。
- 1-5 中的 $f$ 由 `defs.lean` 严格按题面用 `limUnder atTop` 定义为数列极限
  $\lim_{n\to\infty}(1+\frac{|x|}{n})^{n/x}$；两结论分别为右极限 $e$ 与左极限 $e^{-1}$，
  编码为 `p1_5_stmt` 中两个单侧极限的合取。
- 1-6 用 `HasDerivAt ... (8 * (Real.log 2 + 3 / 2)) 1` 表示 $f$ 在 $x=1$ 处可导
  且导数为 $8(\ln 2+\frac32)$。
- 1-7 中 $x=1$ 处原式无定义，故以 `∀ x : ℝ, x ≠ 1 →` 为前提，用 `HasDerivAt`
  表示在 $x\ne1$ 处导数为 $\frac{1}{1-2x+2x^2}$。
- `p1_stmt` 为七个小问结论的合取。
-/

/-- 1-1：$\lim_{x\to64}\frac{\sqrt{x}-8}{\sqrt[3]{x}-4}=3$。 -/
abbrev p1_1_stmt : Prop :=
  Tendsto (fun x : ℝ => (Real.sqrt x - 8) / (Real.rpow x (1 / 3) - 4))
    (𝓝[≠] 64) (𝓝 3)

/-- 1-2：$\lim_{n\to\infty}(\tan\frac1n+\cos\frac1n)^n=e$。 -/
abbrev p1_2_stmt : Prop :=
  Tendsto
    (fun n : ℕ =>
      Real.rpow (Real.tan (1 / (n : ℝ)) + Real.cos (1 / (n : ℝ))) (n : ℝ))
    atTop (𝓝 (Real.exp 1))

/-- 1-3：$\lim_{x\to+\infty}(\sqrt[3]{x+1}-\sqrt[3]{x-1})=0$。 -/
abbrev p1_3_stmt : Prop :=
  Tendsto (fun x : ℝ => Real.rpow (x + 1) (1 / 3) - Real.rpow (x - 1) (1 / 3))
    atTop (𝓝 0)

/-- 1-4：$\lim_{x\to0}\frac{(2^x-1)\tan x+2\sin^2x}{x^2}=2+\ln2$。 -/
abbrev p1_4_stmt : Prop :=
  Tendsto
    (fun x : ℝ =>
      ((Real.rpow 2 x - 1) * Real.tan x + 2 * Real.sin x ^ 2) / x ^ 2)
    (𝓝[≠] 0) (𝓝 (2 + Real.log 2))

/-- 1-5：设 $f(x)=\lim_{n\to\infty}(1+\frac{|x|}{n})^{n/x}$，
则 $\lim_{x\to0^+}f(x)=e$ 且 $\lim_{x\to0^-}f(x)=e^{-1}$。 -/
abbrev p1_5_stmt : Prop :=
  Tendsto f (𝓝[>] 0) (𝓝 (Real.exp 1)) ∧
    Tendsto f (𝓝[<] 0) (𝓝 (Real.exp (-1)))

/-- 1-6：设 $f(x)=(x+1)^{x+2}$，则 $f'(1)=8(\ln2+\frac32)=8\ln2+12$。 -/
abbrev p1_6_stmt : Prop :=
  HasDerivAt (fun x : ℝ => Real.rpow (x + 1) (x + 2))
    (8 * (Real.log 2 + 3 / 2)) 1

/-- 1-7：设 $f(x)=\arctan\frac{x}{1-x}$，则对 $x\ne1$ 有
$f'(x)=\frac{1}{1-2x+2x^2}$。 -/
abbrev p1_7_stmt : Prop :=
  ∀ x : ℝ, x ≠ 1 →
    HasDerivAt (fun y : ℝ => Real.arctan (y / (1 - y)))
      (1 / (1 - 2 * x + 2 * x ^ 2)) x

/-- 第 1 题：七个小问的结论同时成立。 -/
abbrev p1_stmt : Prop :=
  p1_1_stmt ∧ p1_2_stmt ∧ p1_3_stmt ∧ p1_4_stmt ∧ p1_5_stmt ∧ p1_6_stmt ∧ p1_7_stmt

end

end awesome_exams.ma101a.midterm.y2023_fall.p1
