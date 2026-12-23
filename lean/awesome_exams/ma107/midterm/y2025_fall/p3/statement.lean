module

public import awesome_exams.ma107.midterm.y2025_fall.p3.defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p3

open scoped Matrix

@[expose] public section

/-!
# 2025 秋 高等代数 I 期中 第 3 题

设 $V = M_2(\mathbb{R})$，$A = \begin{bmatrix} 1 & -3 \\ -1 & 5 \end{bmatrix}$，
$T : V \to V,\ X \mapsto A X$，$B = (b_1, b_2, b_3, b_4)$ 为题设有序基；
相关对象由 `defs.lean` 给出。本文件把题面 (i)(ii) 两问精确形式化为两个 `Prop`：
- `p3_1_stmt`：有序向量组 `basisB` 确实构成 $V$ 的一组有序基 `b : Module.Basis (Fin 4) ℝ V`，
  且线性变换 `T` 在基 `b` 下的标准矩阵表示 `LinearMap.toMatrix b b T` 等于目标 $4 \times 4$ 矩阵；
- `p3_2_stmt`：线性变换 `T` 的核 `LinearMap.ker T = ⊥`（仅含零矩阵）。
-/

/-- 第 3(i) 题：`basisB` 构成 $V$ 的有序基 `b`，且 `T` 在该基下的矩阵表示
`LinearMap.toMatrix b b T` 等于题设求得的 $4 \times 4$ 矩阵。 -/
abbrev p3_1_stmt : Prop :=
  ∃ b : Module.Basis (Fin 4) ℝ V,
    (∀ i : Fin 4, b i = basisB i) ∧
    LinearMap.toMatrix b b T = !![2, 1, -6, 3; 0, 1, 0, -3; -1, -1, 4, 0; 0, -1, 0, 5]

/-- 第 3(ii) 题：`T` 的核为平凡子空间 `⊥`（即 $\operatorname{Ker}(T) = \{0\}$）。 -/
abbrev p3_2_stmt : Prop :=
  LinearMap.ker T = ⊥

end

end awesome_exams.ma107.midterm.y2025_fall.p3
