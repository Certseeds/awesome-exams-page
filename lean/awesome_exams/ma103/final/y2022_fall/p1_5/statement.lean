module

public import awesome_exams.ma103.final.y2022_fall.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p1_5

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 选择题 1-5

问四个 `3 × 3` 实矩阵中哪个与单位矩阵相合（`∃ P, det P ≠ 0 ∧ Pᵀ M P = 1`）。
由 Sylvester 惯性定理，实对称矩阵与 `I₃` 相合当且仅当它是正定矩阵。

- (A) 全 `1` 矩阵秩为 `1`，不是正定，不相合；
- (B) 顺序主子式为 `1, 3, 20 > 0`，是正定矩阵，故与 `I₃` 相合；
- (C) `det = -38 < 0`，不是正定（惯性为 `(2,1)`），不相合；
- (D) 第一、三行相同，秩为 `2`，不是正定，不相合。
-/

/-- 1-5 题：四个候选矩阵中，恰有选项 (B) 的矩阵与单位矩阵相合，
其余三个都不与单位矩阵相合。 -/
abbrev p1_5_stmt : Prop :=
  IsCongruentToIdentity matB ∧
    ¬ IsCongruentToIdentity matA ∧
    ¬ IsCongruentToIdentity matC ∧
    ¬ IsCongruentToIdentity matD

end

end awesome_exams.ma103.final.y2022_fall.p1_5
