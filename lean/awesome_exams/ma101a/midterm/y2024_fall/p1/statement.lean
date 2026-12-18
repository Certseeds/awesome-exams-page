module

public import awesome_exams.ma101a.midterm.y2024_fall.p1.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2024_fall.p1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2024 秋 期中 第 1 题（计算题 1-1~1-6）

原题面（一、计算题，要求写出详细的计算过程，每小题 6 分，共 36 分）：

- 1-1：求极限 $\lim \limits_{n \to \infty} (1 + \frac{1}{n})^{3n+1}$；
- 1-2：设 $y = \ln (x + \frac{1}{x})$，求 $y'$；
- 1-3：设 $f(x) = |\sin x|^3$，求 $f'(x)$；
- 1-4：求极限 $\lim \limits_{x \to +\infty} \ln(\arctan x)$；
- 1-5：设 $f(x) = \frac{e^x \arctan x}{x}$，求 $f'(x)$；
- 1-6：求极限 $\lim \limits_{x \to 0} \frac{\sin (\sin^2 x)}{1 - \cos x}$。

形式化约定与关键编码选择：

- 极限统一用 `Filter.Tendsto`：
  - 数列极限 $n \to \infty$ 用 `atTop`（`n : ℕ`，公式中把 `n` 转为 `(n : ℝ)`）；
  - $x \to +\infty$ 用 `atTop`（`x : ℝ`）；
  - $x \to 0$ 且表达式在 $0$ 处无定义（分母为 $0$）时用去心邻域 `𝓝[≠] 0`。
- 1-1：被求极限的数列是 `Real.rpow (1 + 1 / (n : ℝ)) (3 * (n : ℝ) + 1)`。
  使用 `Real.rpow` 因为指数 $3n+1$ 是实数幂；底 $1+1/n>0$（且 $n=0$ 时底为 $1$，
  对 `atTop` 极限无影响）。数学上
  $(1+\frac1n)^{3n+1}=((1+\frac1n)^n)^3(1+\frac1n)\to e^3$，
  故极限值为 `Real.exp 3`。
- 1-2：$\ln(x+\frac1x)$ 的实定义域为 $x>0$；命题对一切 $x\ne0$ 陈述。
  在 $x\ne0$ 处，`x + 1 / x ≠ 0`（因 $x^2+1>0$），且 Mathlib 的 `Real.log`
  在非零实数上可导（负值处为 $\ln|x|$，导数仍为 $1/x$），所以 `HasDerivAt` 对
  所有 $x\ne0$ 成立。链式法则给出
  $$y'=\frac{1-\frac{1}{x^2}}{x+\frac{1}{x}}.$$
  对 $x\ne0$，
  $\frac{1-\frac{1}{x^2}}{x+\frac{1}{x}}
   =\frac{(x^2-1)/x^2}{(x^2+1)/x}
   =\frac{x^2-1}{x(x^2+1)}$，
  两种形式等价；`p1_2_stmt` 采用有理形式 `(x ^ 2 - 1) / (x * (x ^ 2 + 1))`，
  避免表达式中出现嵌套除法。
- 1-3：命题编码沿用 `y2020_fall/p2` 的 2-3 风格，用 `deriv f1_3 x` 给出
  对一切实数 $x$ 的导数公式 `3 * Real.sin x * |Real.sin x| * Real.cos x`。
  在 $\sin x\ne0$ 处这由 $|\sin x|^3=\pm\sin^3x$ 直接得到；在 $\sin x=0$ 的点，
  两侧都为 `0`（$|u|^3$ 在 $u=0$ 处可导且导数为 $0$）。
- 1-4：`Real.arctan` 在 $x\to+\infty$ 时趋于 $\pi/2$，且 `Real.log` 在
  $\pi/2>0$ 处连续，故极限为 `Real.log (Real.pi / 2)`。
- 1-5：$f(x)=\frac{e^x\arctan x}{x}$ 的定义域为 $x\ne0$，命题显式给出该条件。
  由乘积/商法则，
  $$f'(x)=\frac{e^x\arctan x}{x}+\frac{e^x}{x(1+x^2)}-\frac{e^x\arctan x}{x^2}
   =\frac{e^x\bigl((x-1)\arctan x+\frac{x}{1+x^2}\bigr)}{x^2},$$
  即 `Real.exp x * ((x - 1) * Real.arctan x + x / (1 + x ^ 2)) / x ^ 2`。
- 1-6：分母 $1-\cos x$ 在 $x=0$ 处为 $0$（Lean 中 `a/0=0`，不能用 `𝓝 0`），
  故用 `𝓝[≠] 0`。由 $\sin(\sin^2 x)\sim\sin^2x\sim x^2$ 与
  $1-\cos x\sim \frac{x^2}{2}$，极限为 `2`。
- `autoImplicit = false`，所有变量均显式标注为 `ℝ` 或 `ℕ`。
- `p1_stmt` 为六个小题结论的合取。
-/

/-- 1-1：$\lim_{n\to\infty}(1+\frac{1}{n})^{3n+1}=e^3$。 -/
abbrev p1_1_stmt : Prop :=
  Tendsto
    (fun n : ℕ => Real.rpow (1 + 1 / (n : ℝ)) (3 * (n : ℝ) + 1))
    atTop (𝓝 (Real.exp 3))

/-- 1-2：设 $y = \ln(x+\frac{1}{x})$，则对一切 $x\ne0$ 有
$$y' = \frac{1-\frac{1}{x^2}}{x+\frac{1}{x}} = \frac{x^2-1}{x(x^2+1)}.$$
（原题实定义域为 $x>0$；这里按任务约定在 $x\ne0$ 上陈述，见模块文档。） -/
abbrev p1_2_stmt : Prop :=
  ∀ x : ℝ, x ≠ 0 →
    HasDerivAt f1_2 ((x ^ 2 - 1) / (x * (x ^ 2 + 1))) x

/-- 1-3：设 $f(x)=|\sin x|^3$，则对一切实数 $x$ 有
$$f'(x) = 3\sin x\,|\sin x|\,\cos x.$$ -/
abbrev p1_3_stmt : Prop :=
  ∀ x : ℝ, deriv f1_3 x = 3 * Real.sin x * |Real.sin x| * Real.cos x

/-- 1-4：$\lim_{x\to+\infty}\ln(\arctan x)=\ln\frac{\pi}{2}$。 -/
abbrev p1_4_stmt : Prop :=
  Tendsto (fun x : ℝ => Real.log (Real.arctan x))
    atTop (𝓝 (Real.log (Real.pi / 2)))

/-- 1-5：设 $f(x)=\frac{e^x\arctan x}{x}$，则对一切 $x\ne0$ 有
$$f'(x)=\frac{e^x\left((x-1)\arctan x+\frac{x}{1+x^2}\right)}{x^2}.$$ -/
abbrev p1_5_stmt : Prop :=
  ∀ x : ℝ, x ≠ 0 →
    HasDerivAt f1_5
      (Real.exp x * ((x - 1) * Real.arctan x + x / (1 + x ^ 2)) / x ^ 2) x

/-- 1-6：$\lim_{x\to0}\frac{\sin(\sin^2 x)}{1-\cos x}=2$（$x=0$ 处分母为 $0$，
故用去心邻域 `𝓝[≠] 0`）。 -/
abbrev p1_6_stmt : Prop :=
  Tendsto
    (fun x : ℝ => Real.sin (Real.sin x ^ 2) / (1 - Real.cos x))
    (𝓝[≠] 0) (𝓝 2)

/-- 第 1 题：六个小题的结论同时成立。 -/
abbrev p1_stmt : Prop :=
  p1_1_stmt ∧ p1_2_stmt ∧ p1_3_stmt ∧ p1_4_stmt ∧ p1_5_stmt ∧ p1_6_stmt

end

end awesome_exams.ma101a.midterm.y2024_fall.p1
