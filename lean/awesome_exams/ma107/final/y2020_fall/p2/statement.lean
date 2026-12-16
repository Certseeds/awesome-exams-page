module

public import awesome_exams.ma107.final.y2020_fall.p2.defs

set_option linter.style.header false

namespace awesome_exams.ma107.final.y2020_fall.p2

@[expose] public section

/-!
# 2020 秋 高等代数 I 期末 第 2 题

本单元只推进可形式化的第 2-3 题（第 2-1、2-2 题依赖题面中缺失的 `A` 的具体元素，
无法唯一形式化）。

设 `A` 为 `3 × 5` 实矩阵，`R(A)` 为 `A` 的行空间（`A` 的三行张成的 `ℝ⁵` 的子空间），
`C(A)` 为 `A` 的列空间（`ℝ³` 的子空间）。本文件形式化第 2-3 题：
映射 `T : X ↦ A X` 是 `R(A) → C(A)` 的满线性映射。
-/

/-- 第 2-3 题：存在线性映射 `T : R(A) → C(A)`，其底层函数为 `X ↦ A X`，且 `T` 是满射。 -/
abbrev p2_3_stmt : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 5) ℝ,
    ∃ T : rowSpace A →ₗ[ℝ] colSpace A,
      (∀ x : rowSpace A, T x = Tfun A x) ∧ Function.Surjective T

end

end awesome_exams.ma107.final.y2020_fall.p2
