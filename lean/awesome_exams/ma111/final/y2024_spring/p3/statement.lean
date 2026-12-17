module

public import awesome_exams.ma111.final.y2024_spring.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p3

@[expose] public section

/-!
# 2024 春 高等代数 II 期末 第 3 题：命题

题面：在 $M_n(k)$ 上定义等价关系 $\sim$：$A \sim B$ 当且仅当存在可逆
$S \in M_n(k)$ 使 $B = S^{\mathsf T} A S$。
- 3-1：$k = \mathbb{C}$、$n = 2$ 时求 $M_n(k)/\sim$ 的一组完全代表元；
- 3-2：$k = \mathbb{R}$、$n = 2$ 时求 $M_n(k)/\sim$ 的一组完全代表元。

## 命题形式

对全部 $2 \times 2$ 矩阵 $A \in M_2(k)$（不加对称限制），断言存在**唯一**的候选代表元
$B \in \mathrm{Reps}$ 使 $A \sim B$（`Congruent A B`，即存在可逆 $S$ 使
$B = S^{\mathsf T} A S$）。`∃! B, B ∈ Reps ∧ Congruent A B` 同时编码了：
- **完备性**：每个矩阵都合同于集合中的某个代表元；
- **唯一性（两两不合同）**：不同代表元必属于不同合同类。

`p3_stmt` 为 3-1 与 3-2 两条命题的合取。
-/

/-- 第 3-1 题：$k = \mathbb{C}$、$n = 2$ 时，对任意 $A \in M_2(\mathbb{C})$，
存在唯一的 `B ∈ RepsC` 使 `Congruent A B`。即 `RepsC` 是 $M_2(\mathbb{C}) / {\sim}$
的一组完全代表元。 -/
abbrev p3_1_stmt : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℂ, ∃! B : Matrix (Fin 2) (Fin 2) ℂ,
    B ∈ RepsC ∧ Congruent A B

/-- 第 3-2 题：$k = \mathbb{R}$、$n = 2$ 时，对任意 $A \in M_2(\mathbb{R})$，
存在唯一的 `B ∈ RepsR` 使 `Congruent A B`。即 `RepsR` 是 $M_2(\mathbb{R}) / {\sim}$
的一组完全代表元。 -/
abbrev p3_2_stmt : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℝ, ∃! B : Matrix (Fin 2) (Fin 2) ℝ,
    B ∈ RepsR ∧ Congruent A B

/-- 第 3 题（3-1 与 3-2 两小问）的合取。 -/
abbrev p3_stmt : Prop := p3_1_stmt ∧ p3_2_stmt

end

end awesome_exams.ma111.final.y2024_spring.p3
