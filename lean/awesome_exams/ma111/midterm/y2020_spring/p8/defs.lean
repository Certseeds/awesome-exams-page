module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p8

@[expose] public section

/-!
# 2020 春 高等代数 II 期中 第 8 题：定义

题面：对每个 $A \in M_n(\mathbb{C})$，定义
$$C_A = \{B \in M_n(\mathbb{C}) \mid AB = BA\}.$$
本题依次讨论：$C_A$ 是 $M_n(\mathbb{C})$ 的线性子空间；$\dim C_A$ 与 $A$ 的最小多项式
次数 $m$ 的关系；相似矩阵的 $C_A$ 之间的关系；Jordan 块的 $C_A$ 的维数；以及一般矩阵的
$\dim C_A$ 的下界。

本文件给出如下定义：

- `CSet A`：$C_A$ 作为集合，即 `{B | A * B = B * A}`。矩阵元素按标准行/列约定
  `(M)_{i,j} = M i j`，`Fin n` 的指标取 `0, …, n - 1`。
- `CA A`：$C_A$ 作为 `ℂ`-向量空间 `Matrix (Fin n) (Fin n) ℂ` 的线性子空间
  （`Submodule ℂ`），其底层集合为 `CSet A`。8-1 的“$C_A$ 是线性子空间”即断言
  `CSet A` 是某个 `Submodule` 的底层集合；`CA A` 给出这一子空间结构。
- `AreSimilar A A'`：矩阵相似，即存在可逆矩阵 $P$ 使 $A' = P^{-1} A P$。
  可逆性用 `IsUnit P.det` 表示（在域 `ℂ` 上等价于 `P.det ≠ 0`），与答案中
  “设 $A' = P^{-1} A P$，其中 $P$ 可逆”的约定一致。`P⁻¹` 为 Mathlib 的矩阵逆。
- `jordanBlock n lam`：`n` 阶 Jordan 块 $J_n(\lambda)$，主对角线全为 `lam`、上超对角线
  `(i, i + 1)` 全为 `1`、其余为 `0`（上超对角线为 $1$ 的约定与 2024 春期末第 8 题
  一致）。

关于 `n = 0` 的退化情形：`Matrix (Fin 0) (Fin 0) ℂ` 是零环（`1 = 0`），此时 $C_A$
只有零元，`Module.finrank ℂ (CA A) = 0`；`minpoly ℂ A` 的次数也为 `0`。8-1 至 8-5 的
命题在 `n = 0` 时仍为真（8-2 给出 `0 ≥ 0`，8-4 给出 `0 = 0`，8-5 给出 `0 ≥ 0`；
8-3 中 `IsUnit P.det` 恒成立且可取恒等变换），故本文件不对 `n` 加正性假设。
`jordanBlock 0 lam` 是空矩阵。
-/

/-- $C_A$ 作为集合：所有与 $A$ 可交换的 $n$ 阶复矩阵。
`B ∈ CSet A ↔ A * B = B * A`。 -/
def CSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {B | A * B = B * A}

/-- $C_A$ 作为 $M_n(\mathbb{C})$ 的线性子空间：底层集合为 `CSet A`，即所有满足
`A * B = B * A` 的矩阵 `B`。对加法、数乘的封闭性分别由矩阵乘法的分配律与
`mul_smul_comm`、`smul_mul_assoc` 给出：
若 `A * B = B * A`、`A * C = C * A`，则 `A * (B + C) = (B + C) * A`；
若 `A * B = B * A` 且 `c : ℂ`，则 `A * (c • B) = (c • B) * A`。 -/
def CA {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := CSet A
  add_mem' := by
    intro B C hB hC
    simp only [CSet, Set.mem_ofPred_eq] at hB hC ⊢
    rw [mul_add, add_mul, hB, hC]
  zero_mem' := by
    simp only [CSet, Set.mem_ofPred_eq]
    simp
  smul_mem' := by
    intro c B hB
    simp only [CSet, Set.mem_ofPred_eq] at hB ⊢
    rw [mul_smul_comm, smul_mul_assoc, hB]

/-- 矩阵相似：`AreSimilar A A'` 表示存在可逆矩阵 $P$（即 `IsUnit P.det`）使
$A' = P^{-1} A P$。方向与答案一致（答案设 $A' = P^{-1} A P$）。
在域上 `IsUnit P.det` 等价于 `P.det ≠ 0`，此时 `P * P⁻¹ = 1` 且 `P⁻¹ * P = 1`
（`Matrix.mul_nonsing_inv`、`Matrix.nonsing_inv_mul`）。 -/
def AreSimilar {n : ℕ} (A A' : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P.det ∧ A' = P⁻¹ * A * P

/-- `n` 阶 Jordan 块 $J_n(\lambda)$：主对角线 `(i, i)` 全为 `lam`，上超对角线
`(i, i + 1)`（即 `i.val + 1 = j.val`）全为 `1`，其余位置为 `0`。 -/
def jordanBlock (n : ℕ) (lam : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = j then lam else if i.val + 1 = j.val then 1 else 0

end

end awesome_exams.ma111.midterm.y2020_spring.p8
