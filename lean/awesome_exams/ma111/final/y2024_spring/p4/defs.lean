module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p4

@[expose] public section

open scoped ComplexInnerProductSpace

/-!
# 2024 春 高等代数 II 期末 第 4 题：定义

题面：设 $M$ 为 $\mathbb{C}$ 上有限维内积空间。对有序基 $B = (b_1, \dots, b_m)$，
记 $G_B$ 为其 Gram 矩阵；一对对偶基（dual bases）是 $M$ 的两个有序基
$B = (b_1, \dots, b_m)$ 与 $C = (c_1, \dots, c_m)$，满足
$$
\langle b_i, c_j \rangle_M = \delta_{ij}
$$
其中 $\delta_{ij} = 1$（$i = j$）或 $0$（$i \neq j$）。

本文件抽取题面约定的对象：
- `Gram b`：有序基 $b$ 的 Gram 矩阵，第 $(i, j)$ 元为内积 $\langle b_i, b_j \rangle$。
- `Dual b c`：有序基 $b$ 与 $c$ 互为对偶基，即
  $\langle b_i, c_j \rangle = \delta_{ij}$ 对一切 $i, j$ 成立。

内积空间载体记为 `E`，其内积使用 Mathlib 的 `⟪x, y⟫`
（在 $\mathbb{C}$ 上对第一变量共轭线性、对第二变量线性；与题面 $\langle \cdot, \cdot \rangle_M$
对应）。有序基用 `Module.Basis (Fin m) ℂ E` 表示，`m` 为基向量的个数。
-/

/-- 有序基 `b` 的 Gram 矩阵：第 $(i, j)$ 元为内积 $\langle b_i, b_j \rangle$。 -/
noncomputable def Gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}
    (b : Module.Basis (Fin m) ℂ E) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => ⟪b i, b j⟫

/-- 有序基 `b` 与 `c` 互为对偶基：对一切 $i, j$ 有
$\langle b_i, c_j \rangle = \delta_{ij}$，即
`⟪b i, c j⟫ = if i = j then 1 else 0`。 -/
def Dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}
    (b c : Module.Basis (Fin m) ℂ E) : Prop :=
  ∀ i j : Fin m, ⟪b i, c j⟫ = if i = j then (1 : ℂ) else 0

end

end awesome_exams.ma111.final.y2024_spring.p4
