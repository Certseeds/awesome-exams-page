module

public import awesome_exams.ma103.final.y2022_fall.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p1_3

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 选择题 1-3

设 `A` 为 `n × n` 实对称矩阵。题目问哪一项必须成立。正确选项是 (D)：
存在正交矩阵 `Q`，使 `Qᵀ A Q` 为对角矩阵（实对称矩阵的谱定理）。

其余选项不必然成立：
- (A) 不一定有 `n` 个互异特征值（例如 `A = I` 只有特征值 `1`）；
- (B) 实对称矩阵的复特征值一定全为实数，故 B 错；
- (C) 属于同一特征值的线性无关特征向量不必两两正交
  （例如 `A = I` 的任意一组非正交基），故 C 错；
- (D) 谱定理给出正交对角化，正确。
-/

/-- 1-3 题（正确选项 D）：对任意 `n` 与任意实对称 `n × n` 矩阵 `A`，
存在正交矩阵 `Q` 与实向量 `d`，使得 `Qᵀ * A * Q = diagonal d`。 -/
abbrev p1_3_stmt : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    Aᵀ = A →
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
        IsOrthogonal Q ∧ Qᵀ * A * Q = Matrix.diagonal d

end

end awesome_exams.ma103.final.y2022_fall.p1_3
