module

public import awesome_exams.ma103.final.y2022_fall.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p1_2

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 选择题 1-2

设 `P` 为 `5 × 5` 置换矩阵。题目问哪一项是 **false**。正确选项是 (C)：
存在 `5 × 5` 实置换矩阵不能由可逆实矩阵相似对角化（例如含一个 3-轮换的置换矩阵
特征多项式含 `x² + x + 1`，其特征值不全为实数，故不可在 `ℝ` 上对角化）。

本命题同时编码四个选项的真假：
- (A) 每个置换矩阵都是正交矩阵（`Pᵀ P = 1`）；
- (B) 每个置换矩阵都有实特征向量（例如全 `1` 向量满足 `P *ᵥ 1 = 1`；
  这里按“存在实特征值对应的非零实特征向量”理解）；
- (C) 存在一个置换矩阵不可在实数域上对角化（即 C 为假）；
- (D) 齐次方程 `P x = 0` 只有零解（置换矩阵可逆）。
-/

/-- 1-2 题：选项 (A)(B)(D) 对所有 `5 × 5` 置换矩阵成立，选项 (C) 为假
（存在不可实对角化的 `5 × 5` 置换矩阵）。 -/
abbrev p1_2_stmt : Prop :=
  (∀ P : Matrix (Fin 5) (Fin 5) ℝ, IsPermutationMatrix P → IsOrthogonal P) ∧
    (∀ P : Matrix (Fin 5) (Fin 5) ℝ, IsPermutationMatrix P →
      ∃ (lam : ℝ) (v : Fin 5 → ℝ), v ≠ 0 ∧ P *ᵥ v = lam • v) ∧
    (∃ P : Matrix (Fin 5) (Fin 5) ℝ,
      IsPermutationMatrix P ∧ ¬ IsDiagonalizableOverR P) ∧
    (∀ P : Matrix (Fin 5) (Fin 5) ℝ, IsPermutationMatrix P →
      ∀ v : Fin 5 → ℝ, P *ᵥ v = 0 → v = 0)

end

end awesome_exams.ma103.final.y2022_fall.p1_2
