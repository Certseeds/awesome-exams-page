module

public import awesome_exams.ma107.midterm.y2025_fall.p4.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p4

open scoped Matrix

@[expose] public section

/-!
# 2025 秋 高等代数 I 期中 第 4 题

设 `K` 为任意域，`n` 为自然数，`A, B : Matrix (Fin n) (Fin n) K` 为两个同阶非零方阵
（`IsNonzero A`、`IsNonzero B`）。本文件把题面 (i)(ii)(iii) 三问精确形式化为三个 `Prop`：
- `p4_1_stmt`：若 `A, B` 都可逆，则 `AB` 与 `BA` 都可逆；
- `p4_2_stmt`：`rank (AB) ≤ rank A`；
- `p4_3_stmt`：`rank (A + B) ≤ rank A + rank B`。
-/

/-- 第 4(i) 题：对任意域 `K`、任意自然数 `n` 及任意同阶非零方阵 `A, B`，
若 `A` 与 `B` 都可逆，则乘积 `A * B` 与 `B * A` 都可逆（逻辑方向为蕴含）。 -/
abbrev p4_1_stmt : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K),
    IsNonzero A → IsNonzero B → IsInvertible A → IsInvertible B →
      IsInvertible (A * B) ∧ IsInvertible (B * A)

/-- 第 4(ii) 题：对任意域 `K`、任意自然数 `n` 及任意同阶非零方阵 `A, B`，
`rank (A * B) ≤ rank A`。 -/
abbrev p4_2_stmt : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K),
    IsNonzero A → IsNonzero B → rank (A * B) ≤ rank A

/-- 第 4(iii) 题：对任意域 `K`、任意自然数 `n` 及任意同阶非零方阵 `A, B`，
`rank (A + B) ≤ rank A + rank B`。 -/
abbrev p4_3_stmt : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K),
    IsNonzero A → IsNonzero B → rank (A + B) ≤ rank A + rank B

end

end awesome_exams.ma107.midterm.y2025_fall.p4
