module

public import awesome_exams.ma111.final.y2024_spring.p4.defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p4

@[expose] public section

open scoped ComplexInnerProductSpace

/-!
# 2024 春 高等代数 II 期末 第 4 题：命题

题面：设 $M$ 为 $\mathbb{C}$ 上有限维内积空间。对有序基 $B$，记 $G_B$ 为其 Gram 矩阵。
一对对偶基是 $M$ 的两个有序基 $B = (b_1, \dots, b_m)$、$C = (c_1, \dots, c_m)$，满足
$\langle b_i, c_j \rangle_M = \delta_{ij}$。

- **4-1**：设 $b, c$ 为对偶基，给出 $v \in M$ 作为 $b_1, \dots, b_m$ 线性组合的简洁公式。
  在 Mathlib 的内积约定（对第一变量共轭线性、对第二变量线性）下，该公式为
  $v = \sum_{i} \langle c_i, v \rangle\, b_i$，即 `p4_1_stmt`。
- **4-2**：设 $b$ 为有序基，证明存在 $c_1, \dots, c_m \in M$ 使 $b, c$ 为对偶基；
  本文件写成存在有序基 `c` 使 `Dual b c`，即 `p4_2_stmt`。
- **4-3**：若 $B, C$ 为对偶基，则 $G_B$ 与 $G_C$ 互为逆矩阵；本文件以乘积
  $G_B G_C = 1$（矩阵单位）表达，即 `p4_3_stmt`。
- **4-4**：否定“若 $G_B$ 与 $G_C$ 互为逆矩阵，则 $B, C$ 为对偶基”；本文件写成存在性
  反例：存在有限维复内积空间 $E$ 与 $m = 1$ 的基 $b, c$，使 $G_b G_c = 1$
  但 $b, c$ 不是对偶基，即 `p4_4_stmt`。
-/

/-- 第 4-1 题：设 $M$ 为 $\mathbb{C}$ 上有限维内积空间，$b, c$ 是 $M$ 的一对对偶基
（`Dual b c`），则对任意 $v \in M$，
$$
v = \sum_{i} \langle c_i, v \rangle\, b_i,
$$
即 $v$ 在基 $b$ 下的第 $i$ 个系数为 $\langle c_i, v \rangle$。
（内积对第一变量共轭线性、对第二变量线性；系数取 $\langle c_i, v \rangle$
而非 $\langle v, c_i \rangle$。） -/
abbrev p4_1_stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (m : ℕ) (b c : Module.Basis (Fin m) ℂ E), Dual b c →
      ∀ v : E, v = ∑ i : Fin m, ⟪c i, v⟫ • b i

/-- 第 4-2 题：设 $M$ 为 $\mathbb{C}$ 上有限维内积空间，$b$ 是 $M$ 的任意有序基
（以 `Fin m` 编号）；则存在有序基 $c$ 使 $b$ 与 $c$ 互为对偶基（`Dual b c`）。 -/
abbrev p4_2_stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (m : ℕ) (b : Module.Basis (Fin m) ℂ E),
      ∃ c : Module.Basis (Fin m) ℂ E, Dual b c

/-- 第 4-3 题：设 $M$ 为 $\mathbb{C}$ 上有限维内积空间，$b, c$ 是 $M$ 的一对对偶基，
则 Gram 矩阵 `Gram b` 与 `Gram c` 互为逆矩阵；本文件写成矩阵乘积
`Gram b * Gram c = 1`（其中 `1` 为 $m \times m$ 单位矩阵）。 -/
abbrev p4_3_stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (m : ℕ) (b c : Module.Basis (Fin m) ℂ E), Dual b c → Gram b * Gram c = 1

/-- 第 4-4 题：否定命题“若 $G_B$ 与 $G_C$ 互为逆矩阵，则 $B, C$ 为对偶基”。
本文件以存在性反例表达：存在有限维复内积空间 $E$ 与其上编号集为 `Fin 1`
（即 $m = 1$，一维情形）的基 $b, c$，使 `Gram b * Gram c = 1`
但 `b, c` 不是对偶基（`¬ Dual b c`）。 -/
abbrev p4_4_stmt : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : FiniteDimensional ℂ E) (b c : Module.Basis (Fin 1) ℂ E),
    Gram b * Gram c = 1 ∧ ¬ Dual b c

/-- 第 4 题整题：4-1（对偶基展开公式）、4-2（对偶基存在性）、4-3（对偶基的 Gram 矩阵
互为逆矩阵）与 4-4（逆 Gram 矩阵未必对偶的反例）的合取。 -/
abbrev p4_stmt : Prop :=
  p4_1_stmt ∧ p4_2_stmt ∧ p4_3_stmt ∧ p4_4_stmt

end

end awesome_exams.ma111.final.y2024_spring.p4
