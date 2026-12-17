module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p5

open scoped Matrix

@[expose] public section

/-!
# 2024 春 高等代数 II 期末 第 5 题：定义

题面：考虑 `ℂ` 上的方阵。已知每个矩阵都可以上三角化。证明以下命题：
- 5-1：每个矩阵都是酉可三角化的（存在酉矩阵 `U` 使 `Uᴴ A U` 为上三角矩阵）；
- 5-2：正规矩阵的属于不同特征值的特征空间互相正交；
- 5-3：每个正规矩阵都是酉可对角化的；
- 5-4：矩阵酉可对角化当且仅当它是正规矩阵。

本文件给出上述命题涉及的谓词与记号约定：

- 方阵统一取 `Matrix (Fin n) (Fin n) ℂ`，维数 `n : ℕ`（允许 `n = 0`，见下）。
- `Aᴴ` 为 `A` 的共轭转置（`Matrix.conjTranspose`）；`A *ᵥ v` 为矩阵乘列向量
  （`Matrix.mulVec`），其中 `v : Fin n → ℂ`；`•` 为标量乘。
- `star v` 为向量 `v` 的逐分量共轭；`v ⬝ᵥ w` 为 `dotProduct`
  `∑ i, v i * w i`，故 `star v ⬝ᵥ w = ∑ i, conj (v i) * w i`，即 `ℂ` 上标准 Hermite
  内积 `⟨v, w⟩`（与 `EuclideanSpace ℂ (Fin n)` 的内积一致）。为避免 `EuclideanSpace`
  的类型转换，正交性直接写作 `star v ⬝ᵥ w = 0`。
- `1` 表示矩阵单位元 `I`。
- 退化维数 `n = 0`：`Matrix (Fin 0) (Fin 0) ℂ` 只有一个（空）矩阵，`IsUnitary`、
  `IsNormal`、`IsUpperTriangular` 对空矩阵均成立，`Fin 0 → ℂ` 只有一个零向量，
  各命题在 `n = 0` 时均为真。
-/

/-- 谓词 `IsUnitary U`：`U` 是 `n × n` 复酉矩阵，即 `Uᴴ * U = 1`，
其中 `Uᴴ` 是共轭转置，`1` 是矩阵单位元。有限方阵上左逆与右逆等价
（`Uᴴ * U = 1` 蕴含 `U * Uᴴ = 1`），故取此定义。`n = 0` 时空矩阵满足此式。 -/
def IsUnitary {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Uᴴ * U = 1

/-- 谓词 `IsNormal A`：`A` 是 `n × n` 复正规矩阵，即 `Aᴴ * A = A * Aᴴ`
（`A` 与 `Aᴴ` 交换）。 -/
def IsNormal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Aᴴ * A = A * Aᴴ

/-- 谓词 `IsUpperTriangular M`：`M` 是上三角矩阵，即严格下三角元素全为 `0`：
对任意 `i j : Fin n`，若 `j < i`（即 `j.val < i.val`）则 `M i j = 0`。
对角元 `M i i` 与上三角元 `i < j` 的取值不受限制，故包含对角矩阵。
（Mathlib 的 `Matrix.IsUpperTriangular` 与这里给出的定义等价。） -/
def IsUpperTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, j.val < i.val → M i j = 0

end

end awesome_exams.ma111.final.y2024_spring.p5
