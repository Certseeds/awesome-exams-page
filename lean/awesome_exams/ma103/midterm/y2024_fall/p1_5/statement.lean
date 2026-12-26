module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p1_5

@[expose] public section

/-!
# MA103 2024 秋期中 选择题 1-5

题面：设 `A` 为 `n` 阶幂等实矩阵（`A = A ^ 2`），`I` 为 `n` 阶单位矩阵，
下列哪项关于秩的等式成立？
- (A) `rank A + rank(A - I) > n`；
- (B) `rank A + rank(A - I) < n`；
- (C) `rank A + rank(A - I) = n`；
- (D) `rank A + rank(A - I) = n - 1`。

正确选项为 (C)：幂等矩阵满足 `rank A + rank(I - A) = n`
（由 Sylvester 秩不等式得 `≤ n`，又 `A + (I - A) = I` 得 `≥ n`），
而 `rank(A - I) = rank(I - A)`，故 `rank A + rank(A - I) = n`。
（`n = 1` 时同样成立，建模对任意 `n` 断言该等式。）

其余选项不成立的原因（记录在注释中，不写入命题）：
- (A)(B) 断言严格大于或严格小于 `n`，与精确等式 `= n` 矛盾；
- (D) 给出 `= n - 1`，例如取 `A = 1`（幂等）时 `rank A + rank(A - 1) = n` 而非 `n - 1`。
-/

/-- 1-5 题（正确选项 C）：幂等矩阵满足 `rank A + rank(A - I) = n`。 -/
abbrev p1_5_stmt : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    A ^ 2 = A → Matrix.rank A + Matrix.rank (A - 1) = n

end

end awesome_exams.ma103.midterm.y2024_fall.p1_5
