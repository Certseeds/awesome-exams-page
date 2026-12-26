module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p3

@[expose] public section

/-!
# MA203a 2022 秋 期末 A 卷 第三大题的定义

题面：把函数 $f(x)=x^{1/2}-2x^{3/2}+x^{5/2}$ 按 $1-x$ 的正整数幂展开成幂级数。

建模说明：
- 令 $t = 1 - x$。由于 $x^{1/2} - 2x^{3/2} + x^{5/2} = \sqrt{x}(1-x)^2$，在 $t^0, t^1$ 处系数均为 $0$。
- 对 $m \in \mathbb{N}$，$t^{m+2}$ 的系数为 $\binom{1/2}{m}(-1)^m$（其中广义二项式系数用
  Mathlib 的 `Ring.choose` 表示，与 Mathlib 二项式级数 `binomialSeries` 的系数完全一致）。
  其前几个值为 $1, -\frac12, -\frac18, -\frac1{16}, -\frac5{128}, -\frac7{256}$（$m \ge 1$ 时全为负）。
- 该幂级数在 $t \in [-1, 1]$ 上绝对收敛（$|a_m| \sim C m^{-3/2}$），对应 $x \in [0, 2]$，
  且和函数即为 $f(x) = (1-x)^2 \sqrt{1-(1-x)} = (1-x)^2 \sqrt{x}$。
- 题面中的 $x^{1/2}, x^{3/2}, x^{5/2}$ 在定义域 $x \ge 0$ 上分别对应
  `Real.sqrt x`、`x * Real.sqrt x`、`x^2 * Real.sqrt x`。
-/

/-- 题面给定的函数 $f(x) = x^{1/2} - 2x^{3/2} + x^{5/2} = \sqrt{x}(1-x)^2$（在 $x \ge 0$ 上）。 -/
noncomputable def f (x : ℝ) : ℝ :=
  Real.sqrt x - 2 * (x * Real.sqrt x) + x ^ 2 * Real.sqrt x

/-- 按 $(1-x)$ 的幂展开后的系数：`coeff n` 是 $(1-x)^n$ 的系数，故 `coeff 0 = coeff 1 = 0`，
对 `m : ℕ` 有 `coeff (m + 2) = Ring.choose (1/2) m * (-1)^m`。 -/
noncomputable def coeff : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | m + 2 => Ring.choose (1 / 2 : ℝ) m * (-1 : ℝ) ^ m

end

end awesome_exams.ma203a.final.y2022_fall_a.p3
