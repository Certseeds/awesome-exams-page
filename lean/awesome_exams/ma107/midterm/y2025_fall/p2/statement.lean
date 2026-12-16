module

public import awesome_exams.ma107.midterm.y2025_fall.p2.defs

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p2

open scoped Matrix

@[expose] public section

/-!
# 2025 秋 高等代数 I 期中 第 2 题

设实矩阵 `A` 及空间 `N(A)`、`R(A)`、`C(A)` 与线性映射 `mapRtoC` 由 `defs.lean` 给出。
本文件把两个小问精确形式化为两个 `Prop`：
- `p2_1_stmt`：显式列出的三组向量分别是 `N(A)`、`R(A)`、`C(A)` 的基
  （每组均线性无关，且张成对应的空间）；
- `p2_2_stmt`：由 `A` 定义的映射 `R(A) → C(A)`，`v ↦ Av`，是一个线性同构
  （存在以 `mapRtoC` 为底层线性映射的线性等价）。
-/

/-- 第 2(i) 题中零空间 $N(A)$ 的候选基：
$\{(2, -1, -3, 4)^{\mathsf T}\}$。 -/
def nullBasis : Fin 1 → (Fin 4 → ℝ) :=
  ![![2, -1, -3, 4]]

/-- 第 2(i) 题中行空间 $R(A)$ 的候选基：
$\{(2, 0, 0, -1)^{\mathsf T},\ (0, 4, 0, 1)^{\mathsf T},\ (0, 0, 4, 3)^{\mathsf T}\}$。 -/
def rowBasis : Fin 3 → (Fin 4 → ℝ) :=
  ![![2, 0, 0, -1], ![0, 4, 0, 1], ![0, 0, 4, 3]]

/-- 第 2(i) 题中列空间 $C(A)$ 的候选基：
$\{(1, -2, -1)^{\mathsf T},\ (0, 1, 1)^{\mathsf T},\ (2, 1, -1)^{\mathsf T}\}$。 -/
def colBasis : Fin 3 → (Fin 3 → ℝ) :=
  ![![1, -2, -1], ![0, 1, 1], ![2, 1, -1]]

/-- 第 2(i) 题：`nullBasis` 是 $N(A)$ 的基，`rowBasis` 是 $R(A)$ 的基，
`colBasis` 是 $C(A)$ 的基；即三组向量分别线性无关，且分别张成
$N(A)$、$R(A)$、$C(A)$。 -/
abbrev p2_1_stmt : Prop :=
  (LinearIndependent ℝ nullBasis ∧
    Submodule.span ℝ (Set.range nullBasis) = nullSpace matA) ∧
  (LinearIndependent ℝ rowBasis ∧
    Submodule.span ℝ (Set.range rowBasis) = rowSpace matA) ∧
  (LinearIndependent ℝ colBasis ∧
    Submodule.span ℝ (Set.range colBasis) = colSpace matA)

/-- 第 2(ii) 题：由 `A` 定义的线性映射 `mapRtoC : R(A) → C(A)`，$v \mapsto Av$，
是一个从 $R(A)$ 到 $C(A)$ 的线性同构；等价地，存在线性等价
$e : R(A) \simeq C(A)$，其底层线性映射恰为 `mapRtoC`。 -/
abbrev p2_2_stmt : Prop :=
  ∃ e : rowSpace matA ≃ₗ[ℝ] colSpace matA, e.toLinearMap = mapRtoC matA

end

end awesome_exams.ma107.midterm.y2025_fall.p2
