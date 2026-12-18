module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2022_fall.p3

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2022 秋 期中 第 3 题（证明题：根式数列的极限）

原题面：设 $a>0, b>0$，证明
$$\lim_{n\to\infty}\sqrt[n]{\frac{1}{a^n}+\frac{1}{b^n}}=\frac{1}{\min\{a,b\}}.$$

形式化约定：
- 量词为对任意 `a b : ℝ`，在 `0 < a`、`0 < b` 下，数列
  `fun n : ℕ => Real.rpow (1 / a ^ n + 1 / b ^ n) (1 / (n : ℝ))`
  沿 `atTop`（即 $n\to\infty$）收敛到 `1 / min a b`。
- $n$ 次根 $\sqrt[n]{x}$ 形式化为 `Real.rpow x (1 / (n : ℝ))`（即 $x^{1/n}$）；
  `Real.rpow` 是 Mathlib 的实数幂。当 $a,b>0$ 时底数
  `1 / a ^ n + 1 / b ^ n` 恒正，与通常的实数 $n$ 次根一致。
- 右端按题面写作 `1 / min a b`，其中 `min` 为实数二元最小值；并非
  `min (1 / a) (1 / b)`（两者对正数 $a,b$ 数学上相等，但这里采用题面写法）。
- 这里 `n : ℕ` 从 $0$ 起，但极限是 `atTop`（$n\to\infty$），$n=0$ 处取值不影响极限；
  且 $n=0$ 时 `a ^ 0 = 1`、`b ^ 0 = 1`、`1 / (0 : ℝ) = 0`，表达式仍有定义
  （`Real.rpow 2 0 = 1`），无需为 $n=0$ 另作约定。
- 前提 `0 < a`、`0 < b` 不可省略：它保证底数为正且 `min a b > 0`，从而
  `1 / min a b` 有意义。
- `Tendsto f atTop (𝓝 L)` 表示 $f(n) \to L$（$n \to \infty$），`𝓝 L` 是 `L` 的邻域滤子。
-/

/-- 第 3 题命题：对任意 $a>0, b>0$，有
$$\lim_{n\to\infty}\sqrt[n]{\frac{1}{a^n}+\frac{1}{b^n}}=\frac{1}{\min\{a,b\}}.$$
形式化写作
`Tendsto (fun n : ℕ => Real.rpow (1 / a ^ n + 1 / b ^ n) (1 / (n : ℝ)))`
`atTop (𝓝 (1 / min a b))`。 -/
abbrev p3_stmt : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b →
    Tendsto (fun n : ℕ => Real.rpow (1 / a ^ n + 1 / b ^ n) (1 / (n : ℝ)))
      atTop (𝓝 (1 / min a b))

end

end awesome_exams.ma101a.midterm.y2022_fall.p3
