module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p1_2

@[expose] public section

/-!
# MA103 2024 秋期中 选择题 1-2

题面：设矩阵 `A, B` 满足 `E * A = B`，其中 `E` 为可逆矩阵。下列哪项断言必然成立？
- (A) `N(A) = N(B)`；
- (B) `C(A) = C(B)`；
- (C) `N(Aᵀ) = N(Bᵀ)`；
- (D) `Aᵀ A = Bᵀ B`。

正确选项为 (A)：`E` 可逆，故 `A x = 0 ↔ E * A * x = 0 ↔ B x = 0`，零空间相同。

其余选项不成立的原因（记录在注释中，不写入命题）：
- (B) 左乘可逆矩阵一般改变列空间，例如 `A = !![1, 0; 0, 0]`、`E = !![0, 1; 1, 0]`，
  则 `B = E * A = !![0, 0; 1, 0]`，`C(A)` 由 `(1, 0)ᵀ` 张成而 `C(B)` 由 `(0, 1)ᵀ` 张成；
- (C) `N(Bᵀ) = N(Aᵀ Eᵀ) = E⁻ᵀ (N(Aᵀ))` 一般不等于 `N(Aᵀ)`，例如上面的置换矩阵反例；
- (D) `Bᵀ B = Aᵀ (Eᵀ E) A`，等于 `Aᵀ A` 需要 `Eᵀ E = 1`，可逆矩阵 `E` 未必满足。
-/

/-- 1-2 题（正确选项 A）：左乘可逆矩阵不改变矩阵的零空间（核）。 -/
abbrev p1_2_stmt : Prop :=
  ∀ (m n : ℕ) (E : Matrix (Fin m) (Fin m) ℝ) (A B : Matrix (Fin m) (Fin n) ℝ),
    E.det ≠ 0 → E * A = B →
    LinearMap.ker (Matrix.mulVecLin A) = LinearMap.ker (Matrix.mulVecLin B)

end

end awesome_exams.ma103.midterm.y2024_fall.p1_2
