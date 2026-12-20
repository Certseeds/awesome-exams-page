module

public import awesome_exams.ma103.final.y2021_fall.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p6

@[expose] public section

/-!
# 2021 秋 线性代数 期末 第 6 题

设 `P₂(ℝ)`、`P₁(ℝ)` 为次数不超过 `2`、`1` 的实多项式空间，内积为
`⟨f, g⟩ = ∫_{-1}^{1} f(x)g(x) dx`，`T : P₂(ℝ) → P₁(ℝ)` 为微分算子 `T(f) = f'`。

- 6-a：取标准正交基为归一化 Legendre 多项式：
  `P₂`: `v₁ = √(5/8)(3x²-1)`，`v₂ = √(3/2)x`，`v₃ = 1/√2`；
  `P₁`: `u₁ = √(3/2)x`，`u₂ = 1/√2`。顺序选择使得 6-c 中
  `T(v₁) = √15 u₁`，`T(v₂) = √3 u₂`，`T(v₃) = 0`（奇异值按降序排列）。
- 6-b：`x⁵` 在 `P₁(ℝ)` 上的最佳平方逼近为 `p(x) = (3/7)x`。
- 6-c：奇异值为 `σ₁ = √15`，`σ₂ = √3`。
-/

/-- 第 6-a 题：上述 `{v₁, v₂, v₃}` 与 `{u₁, u₂}` 分别是 `P₂(ℝ)` 与 `P₁(ℝ)` 的标准正交基。 -/
abbrev p6_a_stmt : Prop :=
  IsOrthonormalBasis polyInner p6V P2 ∧ IsOrthonormalBasis polyInner p6U P1

/-- 第 6-b 题：`p(x) = (3/7)x` 属于 `P₁(ℝ)` 且使 `∫_{-1}^{1} (x⁵ - p(x))² dx` 最小。 -/
abbrev p6_b_stmt : Prop :=
  p6bPoly ∈ P1 ∧
    ∀ q : Polynomial ℝ, q ∈ P1 →
      polyL2Sq (Polynomial.X ^ 5 - p6bPoly) ≤
        polyL2Sq (Polynomial.X ^ 5 - q)

/-- 第 6-c 题：微分算子 `T` 满足 `T(v₁) = σ₁ u₁`、`T(v₂) = σ₂ u₂`、`T(v₃) = 0`，
其中 `σ₁ = √15`、`σ₂ = √3` 为 `T` 的两个奇异值。 -/
abbrev p6_c_stmt : Prop :=
  T6 p6v1 = Polynomial.C sigma1 * p6u1 ∧
    T6 p6v2 = Polynomial.C sigma2 * p6u2 ∧
    T6 p6v3 = 0

/-- 第 6 题整题：6-a 至 6-c 的合取。 -/
abbrev p6_stmt : Prop :=
  p6_a_stmt ∧ p6_b_stmt ∧ p6_c_stmt

end

end awesome_exams.ma103.final.y2021_fall.p6
