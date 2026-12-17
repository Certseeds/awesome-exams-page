module

public import Mathlib.LinearAlgebra.Matrix.PosDef

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p1

@[expose] public section

/-!
# 2024 春 高等代数 II 期末 第 1 题：定义

题面：设 $X$ 为实数域 $\mathbb{R}$ 上全体 $n \times n$ 对称矩阵的集合，
$Y \subseteq X$ 为全体半正定（positive semidefinite）矩阵的集合；
对 $A, B \in X$，定义 $A \ge B$ 当且仅当 $A - B \in Y$。

本文件把题面中的对象形式化如下（`n : ℕ` 为矩阵阶数，矩阵下标取 `Fin n`）：

- `X n`：实数域 `ℝ` 上全体 `n × n` 对称矩阵，用子类型
  `{A : Matrix (Fin n) (Fin n) ℝ // A.IsSymm}` 表示，其中 `Matrix.IsSymm A`
  即 `Aᵀ = A`（`A` 对称）；
- `Y A`：矩阵 `A` 是半正定的（即题面中的 `A ∈ Y`），定义为 Mathlib 的
  `Matrix.PosSemidef A`。对实矩阵，`PosSemidef` 定义中的 Hermitian 条件
  `A.IsHermitian` 与对称 `A.IsSymm` 等价（`Matrix.isHermitian_iff_isSymm`），
  故半正定矩阵自动对称，`Y ⊆ X`；
- `ge A B`：`X n` 上关系 $A \ge B$，定义为 `Y (A.1 - B.1)`，即 $A - B$ 半正定，
  也就是题面中的 $A - B \in Y$（`A - B` 半正定时自动对称，故确为 `X n` 的元素）。

`X n` 与 `Y` 均以 `n : ℕ` 为参数；各小问命题在 `statement.lean` 中各自前置
`∀ n : ℕ` 全称量化。
-/

/-- `X n`：实数域 `ℝ` 上所有 `n × n` 对称矩阵的集合，表示为子类型
`{A : Matrix (Fin n) (Fin n) ℝ // A.IsSymm}`；其中 `A.IsSymm` 即 `Aᵀ = A`。 -/
abbrev X (n : ℕ) : Type :=
  {A : Matrix (Fin n) (Fin n) ℝ // A.IsSymm}

/-- `Y A`：实矩阵 `A` 是半正定的，即题面中的 `A ∈ Y`（`Y` 为半正定矩阵全体）。
定义为 Mathlib 的 `Matrix.PosSemidef A`；对实矩阵它蕴含 `A.IsSymm`，
故 `Y A` 自动给出 `A ∈ X n`。 -/
def Y {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.PosSemidef

/-- `ge A B`：`X n` 上的关系 $A \ge B$，定义为 $A - B \in Y$，即 `A - B` 半正定
（`Y (A.1 - B.1)`）。 -/
def ge {n : ℕ} (A B : X n) : Prop :=
  Y (A.1 - B.1)

end

end awesome_exams.ma111.final.y2024_spring.p1
