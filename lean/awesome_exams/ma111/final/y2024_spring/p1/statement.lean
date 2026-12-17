module

public import awesome_exams.ma111.final.y2024_spring.p1.defs

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p1

@[expose] public section

/-!
# 2024 春 高等代数 II 期末 第 1 题：命题

题面：设 `X` 为实数域 `ℝ` 上全体 `n × n` 对称矩阵的集合，`Y ⊆ X` 为全体半正定
矩阵的集合；对 `A, B ∈ X`，定义 `A ≥ B` 当且仅当 `A - B ∈ Y`。
`defs.lean` 中：`X n` 为实对称矩阵的子类型，`Y A` 表示实矩阵 `A` 半正定，
`ge A B` 表示 `Y (A.1 - B.1)`（即 `A - B` 半正定，也即 `A ≥ B`）。

本文件按小问依次声明四个命题（`n : ℕ` 均在全称量词内）：

- `p1_1_stmt`（1-1）：`ge` 是 `X n` 上的偏序：自反、反对称、传递；
- `p1_2_stmt`（1-2）：`Y` 是凸集：`A, B ∈ Y`、`t ∈ [0, 1]` 蕴含
  `t • A + (1 - t) • B ∈ Y`；
- `p1_3_stmt`（1-3）：`A, B ∈ Y` 且 `AB = BA` 蕴含 `AB ∈ Y`；
- `p1_4_stmt`（1-4）：对 `A ∈ X`，`tr(AB) ≥ 0` 对所有 `B ∈ Y` 成立当且仅当
  `A ∈ Y`，即 `Z := {A ∈ X : ∀ B ∈ Y, tr(AB) ≥ 0}` 与 `Y` 相等。

`p1_stmt` 为这四条命题的合取。
-/

/-- 第 1(1) 题：`ge`（即 `A ≥ B ↔ A - B ∈ Y`）是 `X n` 上的偏序，
即对任意 `n : ℕ` 与 `A B C : X n`：
自反 `ge A A`；反对称 `ge A B → ge B A → A = B`；
传递 `ge A B → ge B C → ge A C`。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (n : ℕ) (A B C : X n),
    ge A A ∧ (ge A B → ge B A → A = B) ∧ (ge A B → ge B C → ge A C)

/-- 第 1(2) 题：`Y` 是凸集，即对任意 `n : ℕ`、实数 `t` 满足 `0 ≤ t` 且 `t ≤ 1`
以及 `A B : X n`，若 `A ∈ Y` 且 `B ∈ Y`，则 `t • A + (1 - t) • B ∈ Y`。 -/
abbrev p1_2_stmt : Prop :=
  ∀ (n : ℕ) (t : ℝ) (A B : X n),
    0 ≤ t → t ≤ 1 → Y A.1 → Y B.1 → Y (t • A.1 + (1 - t) • B.1)

/-- 第 1(3) 题：对任意 `n : ℕ` 与 `A B : X n`，若 `A ∈ Y`、`B ∈ Y`
且 `A * B = B * A`，则 `A * B ∈ Y`。 -/
abbrev p1_3_stmt : Prop :=
  ∀ (n : ℕ) (A B : X n),
    Y A.1 → Y B.1 → A.1 * B.1 = B.1 * A.1 → Y (A.1 * B.1)

/-- 第 1(4) 题：对任意 `n : ℕ` 与 `A : X n`，`tr(A * B) ≥ 0` 对所有半正定矩阵
`B` 成立，当且仅当 `A` 半正定（即 `A ∈ Y`）；也就是
`Z := {A ∈ X : tr(A * B) ≥ 0 对所有 B ∈ Y}` 与 `Y` 相等（在 `X n` 中逐点比较）。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (n : ℕ) (A : X n),
    (∀ B : Matrix (Fin n) (Fin n) ℝ, Y B → 0 ≤ (A.1 * B).trace) ↔ Y A.1

/-- 第 1 题（1-1 至 1-4）全部小问的合取。 -/
abbrev p1_stmt : Prop :=
  p1_1_stmt ∧ p1_2_stmt ∧ p1_3_stmt ∧ p1_4_stmt

end

end awesome_exams.ma111.final.y2024_spring.p1
