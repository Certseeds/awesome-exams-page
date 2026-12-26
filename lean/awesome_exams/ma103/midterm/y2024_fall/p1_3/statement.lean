module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p1_3

@[expose] public section

/-!
# MA103 2024 秋期中 选择题 1-3

题面：对任意 `m × n` 实矩阵 `A` 及其简化行阶梯形矩阵 `U`，下列哪项断言必然成立？
- (A) `C(A) = C(Aᵀ A)`；
- (B) `rank(Aᵀ A) = rank A`；
- (C) `C(A) = C(U)`；
- (D) 若 `C(A) = R^m`，则 `Aᵀ A` 可逆。

正确选项为 (B)：实矩阵满足 `N(Aᵀ A) = N(A)`，由秩-零化度定理
`rank(Aᵀ A) = n - dim N(Aᵀ A) = n - dim N(A) = rank A`。

其余选项不成立的原因（记录在注释中，不写入命题）：
- (A) 例 `A = !![1, 1; 0, 0]`：`C(A)` 由 `(1, 0)ᵀ` 张成，
  而 `Aᵀ A = !![1, 1; 1, 1]` 的列空间由 `(1, 1)ᵀ` 张成，二者不等；
- (C) 初等行变换一般改变列空间，例 `A = !![1, 0; 1, 0]` 的 `U = !![1, 0; 0, 0]`，
  `C(A)` 由 `(1, 1)ᵀ` 张成而 `C(U)` 由 `(1, 0)ᵀ` 张成；
- (D) `C(A) = R^m` 仅说明行满秩 `m`，而 `Aᵀ A`（`n × n`）可逆需要列满秩 `n`
  （秩至多 `min m n`），如 `A = !![1, 0]` 时 `C(A) = R¹` 但 `Aᵀ A` 奇异。
-/

/-- 1-3 题（正确选项 B）：实矩阵的 Gram 矩阵 `Aᵀ A` 与 `A` 秩相等。 -/
abbrev p1_3_stmt : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    Matrix.rank (Matrix.transpose A * A) = Matrix.rank A

end

end awesome_exams.ma103.midterm.y2024_fall.p1_3
