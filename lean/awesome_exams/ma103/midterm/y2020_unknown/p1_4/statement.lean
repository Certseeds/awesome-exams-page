module

public import awesome_exams.ma103.midterm.y2020_unknown.p1_4.defs
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p1_4

open scoped Matrix

@[expose] public section

/-!
# 2020 线性代数期中 单选题 1-(4)

`A(t) = [[-1, 2, 3], [-3, 6, 8], [2, -4, t]]`，已知 `rank(A) = 2`，选项：
(A) `t = -6`；(B) `t = 6`；(C) `t ≠ 0`；(D) `t` 可以是任意实数。
正确选项为 (D)：第 2 列恒等于第 1 列的 `-2` 倍，而第 1、3 列构成的左上角
`2 × 2` 子式为 `(-1) * 8 - 3 * (-3) = 1 ≠ 0`，故对一切实数 `t` 秩恒为 `2`。
题设对 `t` 没有任何限制，选项 (D) 的数学含义即 `∀ t : ℝ, rank (A t) = 2`。
-/

/-- 1-(4) 题：正确选项为 (D)，即对任意实数 `t` 矩阵 `A(t)` 的秩都是 `2`。 -/
abbrev p1_4_stmt : Prop :=
  ∀ t : ℝ, Matrix.rank (A t) = 2

end

end awesome_exams.ma103.midterm.y2020_unknown.p1_4
