module

public import awesome_exams.ma103.final.y2023_fall.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p7

open scoped Matrix

@[expose] public section

/-- 第 7-a 题：设 `A, B` 为同阶实方阵，`A` 有 `n` 个互异实特征值且 `AB = BA`，
则 `B` 可对角化。 -/
abbrev p7_a_stmt : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    HasNDistinctRealEigenvalues A → A * B = B * A → IsDiagonalizable B

/-- 第 7-b 题：当 `n = 3` 时，在上述条件下存在次数至多为 `2` 的实系数多项式 `g`，
使得 `B = g(A)`（`Polynomial.aeval A g`）。 -/
abbrev p7_b_stmt : Prop :=
  ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
    HasNDistinctRealEigenvalues A → A * B = B * A →
      ∃ g : Polynomial ℝ, g.natDegree ≤ 2 ∧ B = Polynomial.aeval A g

/-- 第 7-c 题：当 `n > 3` 时，在上述条件下存在次数至多为 `n - 1` 的实系数多项式 `f`，
使得 `B = f(A)`（`Polynomial.aeval A f`）。 -/
abbrev p7_c_stmt : Prop :=
  ∀ (n : ℕ), 3 < n → ∀ A B : Matrix (Fin n) (Fin n) ℝ,
    HasNDistinctRealEigenvalues A → A * B = B * A →
      ∃ f : Polynomial ℝ, f.natDegree ≤ n - 1 ∧ B = Polynomial.aeval A f

/-- 第 7 题总命题：`7-a`、`7-b`、`7-c` 的合取。 -/
abbrev p7_stmt : Prop :=
  p7_a_stmt ∧ p7_b_stmt ∧ p7_c_stmt

/-- 附加问题（允许复特征值版本）7-a：设 `A, B` 为同阶实方阵，`A` 在 $\mathbb{C}$ 中有
`n` 个互异特征值且 `AB = BA`，则 `B` 在 $\mathbb{C}$ 上可对角化。 -/
abbrev p7_complex_a_stmt : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    HasNDistinctComplexEigenvalues A → A * B = B * A → IsDiagonalizableComplex B

/-- 附加问题（允许复特征值版本）7-b：当 `n = 3` 且 `A` 在 $\mathbb{C}$ 中有 3 个互异特征值、
`AB = BA` 时，仍存在次数至多为 `2` 的实系数多项式 `g` 使得 `B = g(A)`。 -/
abbrev p7_complex_b_stmt : Prop :=
  ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
    HasNDistinctComplexEigenvalues A → A * B = B * A →
      ∃ g : Polynomial ℝ, g.natDegree ≤ 2 ∧ B = Polynomial.aeval A g

/-- 附加问题（允许复特征值版本）7-c：当 `n > 3` 且 `A` 在 $\mathbb{C}$ 中有 `n` 个互异特征值、
`AB = BA` 时，仍存在次数至多为 `n - 1` 的实系数多项式 `f` 使得 `B = f(A)`。 -/
abbrev p7_complex_c_stmt : Prop :=
  ∀ (n : ℕ), 3 < n → ∀ A B : Matrix (Fin n) (Fin n) ℝ,
    HasNDistinctComplexEigenvalues A → A * B = B * A →
      ∃ f : Polynomial ℝ, f.natDegree ≤ n - 1 ∧ B = Polynomial.aeval A f

/-- 附加问题（允许复特征值版本）总命题。 -/
abbrev p7_complex_stmt : Prop :=
  p7_complex_a_stmt ∧ p7_complex_b_stmt ∧ p7_complex_c_stmt

end

end awesome_exams.ma103.final.y2023_fall.p7
