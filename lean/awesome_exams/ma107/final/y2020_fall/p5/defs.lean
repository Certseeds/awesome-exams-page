module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma107.final.y2020_fall.p5

@[expose] public section

/-- 第 5 题的循环数据：`k` 满足 `1 ≤ k ≤ dim V`，`α, Aα, …, A^{k-1}α` 线性无关，且
`A^k α = a_0 α + a_1 Aα + ⋯ + a_{k-1} A^{k-1}α`。

注：回忆版题面要求 `a_0, …, a_{k-1}` 不全为 `0`；这一要求在 `A^k α = 0` 时不成立
（如 `A = 0`、`α ≠ 0` 时只能取 `k = 1`、`a_0 = 0`），故此处不包含该要求。 -/
def IsCyclicData {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : Module.End K V) (α : V) (k : ℕ) (a : Fin k → K) : Prop :=
  1 ≤ k ∧ k ≤ Module.finrank K V ∧
    LinearIndependent K (fun i : Fin k => (A ^ (i : ℕ)) α) ∧
    (A ^ k) α = ∑ i : Fin k, a i • (A ^ (i : ℕ)) α

/-- `α` 生成的 `A`-循环子空间 `⟨α, Aα, …, A^{k-1}α⟩`。 -/
def cyclicSubspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : Module.End K V) (α : V) (k : ℕ) : Submodule K V :=
  Submodule.span K (Set.range fun i : Fin k => (A ^ (i : ℕ)) α)

/-- 第 5-2 题中 `A|_M` 在基 `α, Aα, …, A^{k-1}α` 下的矩阵 `B`（友矩阵）：
第 `j` 列（`j + 1 < k`）为 `e_{j+1}`，最后一列为 `(a_0, …, a_{k-1})ᵀ`。 -/
def companionMatrix {K : Type*} [Zero K] [One K] {k : ℕ} (a : Fin k → K) :
    Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j => if (j : ℕ) + 1 = k then a i else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

end

end awesome_exams.ma107.final.y2020_fall.p5
