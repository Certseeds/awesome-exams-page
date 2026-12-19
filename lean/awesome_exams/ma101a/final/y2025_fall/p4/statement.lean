module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2025_fall.p4

@[expose] public section

/-!
# MA101a 2025 秋 期末 第 4 题（证明题：Riemann 和的极限）

原题面：求证 $\exists c$ 满足以下条件且求 $c$：对 $\forall \varepsilon > 0$，
$\exists \delta > 0$ s.t. $1 = x_0 < x_1 < \cdots < x_n = 2$，
$x_i - x_{i-1} < \delta$ 有
$$\left| \sum_{i=1}^n \frac{x_i - x_{i-1}}{x_i} - c \right| < \varepsilon$$

形式化约定：
- 分割用序列 `x : ℕ → ℝ` 编码：条件 `x 0 = 1`、`x n = 2`、
  `∀ i < n, x i < x (i + 1)` 与 `∀ i < n, x (i + 1) - x i < δ`；
  序列在 `n` 之后的值不被使用（等价于 `Fin (n+1) → ℝ` 的有限分割）。
- 结论中的 $c$ 显式取为 `Real.log 2`，并保留存在量词
  `∃ c, c = Real.log 2 ∧ ...` 以对应“求证存在且求 $c$”。
- 和式用 `∑ i ∈ Finset.range n, (x (i + 1) - x i) / x (i + 1)` 表示。
-/

/-- 第 4 题命题：Riemann 和
$\sum_{i=1}^n \frac{x_i - x_{i-1}}{x_i}$ 随分割最大步长趋于 $0$ 而趋于
$\ln 2$。 -/
abbrev p4_stmt : Prop :=
  ∃ c : ℝ, c = Real.log 2 ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (x : ℕ → ℝ),
        x 0 = 1 → x n = 2 →
        (∀ i < n, x i < x (i + 1)) →
        (∀ i < n, x (i + 1) - x i < δ) →
        |(∑ i ∈ Finset.range n, (x (i + 1) - x i) / x (i + 1)) - c| < ε

end

end awesome_exams.ma101a.final.y2025_fall.p4
