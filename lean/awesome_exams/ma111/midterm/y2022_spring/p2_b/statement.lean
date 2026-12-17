module

public import awesome_exams.ma111.midterm.y2022_spring.p2_b.defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p2_b

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 2-B 题

题面：设 `A = (a_{ij}) ∈ M_n(K)` 为 `n` 阶方阵，其中 `a_{ij} = 0`（若 `i = j`）、
`a_{ij} = 1`（若 `i ≠ j`），求 `A` 的最小多项式。

结论：`n = 1` 时 `A = (0)`，最小多项式为 `X`；`n ≥ 2` 时 `A = J - I`，最小多项式为
`(X + 1) * (X - C ((n : K) - 1))`。该公式对任意域 `K` 成立（包括 `n = 0` 于 `K` 的
情形，此时 `(n : K) - 1 = -1`，两因子重合为 `(X + 1) ^ 2`）。
-/

/-- 第 2 题 (2-B)（简答题）：设 `K` 为任意域、`n ≥ 1`，`matrixA n K` 为对角元 `0`、
非对角元 `1` 的 `n × n` 矩阵。则 `matrixA n K` 的最小多项式为 `X`（当 `n = 1`）
或 `(X + 1) * (X - (n - 1))`（当 `n ≥ 2`）；统一写作
`if n = 1 then X else (X + 1) * (X - C ((n : K) - 1))`。 -/
abbrev p2_b_stmt : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ), 0 < n →
    minpoly K (matrixA n K) =
      if n = 1 then (Polynomial.X : Polynomial K)
      else (Polynomial.X + 1) * (Polynomial.X - Polynomial.C ((n : K) - 1))

end

end awesome_exams.ma111.midterm.y2022_spring.p2_b
