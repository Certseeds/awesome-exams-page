module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p7

@[expose] public section

/-!
# 第七大题（列向量组的线性相关性与矩阵方程）

原题字面称 `α₁, …, α_n` 为 `R^3` 中的列向量，令 `A = (α₁, α₂, …, α_n)`、
`β = α₁ + α₂ + ⋯ + α_n`：
(A) 证明 `α₁` 可写为 `α₂, …, α_n` 的线性组合；
(B) 证明线性方程组 `A x = β` 有无穷多解；
(C) 证明若 `n > 2`，则 `A² ≠ 0`（`0` 为 n 阶零矩阵）。

**维数笔误说明**：`A` 由 `n` 个列向量拼成，要使 `A²` 有意义且零矩阵为 `n` 阶方阵，
`A` 必须是 `n × n` 方阵，即 `α_i ∈ ℝⁿ`（`Fin n → ℝ`）。
原题中的 `R^3` 系 `R^n` 的 OCR/排版笔误（若真在 `ℝ³` 中，则 `α₂, …, α_n` 这 `n-1`
个向量线性无关要求 `n - 1 ≤ 3`，且 `A` 只是 `3 × n` 矩阵，`A²` 根本不是 `n` 阶方阵）。
故统一按 `α : Fin n → (Fin n → ℝ)` 建模，矩阵第 `j` 列为 `α j`。
-/

/-- 由 `n` 个 `n` 维列向量拼成的 `n × n` 矩阵 `A = (α₁, …, α_n)`，第 `j` 列为 `α j`。 -/
def matA {n : ℕ} (α : Fin n → (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => α j i

/-- 列向量之和 `β = α₁ + ⋯ + α_n`（0 基下标求和）。 -/
def beta {n : ℕ} (α : Fin n → (Fin n → ℝ)) : Fin n → ℝ :=
  ∑ j : Fin n, α j

/-- 前 `n - 1` 个向量的下标嵌入 `Fin n`：对应 0 基下标 `0, …, n - 2`（即 `α₁, …, α_{n-1}`）。 -/
def headIdx {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

/-- 后 `n - 1` 个向量的下标嵌入 `Fin n`：对应 0 基下标 `1, …, n - 1`（即 `α₂, …, α_n`）。 -/
def tailIdx {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

/-- 公共假设：前 `n - 1` 个向量 `α₁, …, α_{n-1}` 线性相关，
后 `n - 1` 个向量 `α₂, …, α_n` 线性无关。 -/
def Hyp {n : ℕ} (α : Fin n → (Fin n → ℝ)) : Prop :=
  ¬ LinearIndependent ℝ (fun i : Fin (n - 1) => α (headIdx i)) ∧
    LinearIndependent ℝ (fun i : Fin (n - 1) => α (tailIdx i))

/-- 第七大题 (A)：在公共假设及 `0 < n` 下，`α₁`（0 基下标 `0`）可写为
`α₂, …, α_n` 的线性组合。 -/
abbrev p7_1_stmt : Prop :=
  ∀ (n : ℕ) (α : Fin n → (Fin n → ℝ)) (hn : 0 < n), Hyp α →
    ∃ k : Fin (n - 1) → ℝ,
      α ⟨0, hn⟩ = ∑ i : Fin (n - 1), k i • α (tailIdx i)

/-- 第七大题 (B)：在公共假设下，线性方程组 `A x = β` 有无穷多解。 -/
abbrev p7_2_stmt : Prop :=
  ∀ (n : ℕ) (α : Fin n → (Fin n → ℝ)), Hyp α →
    Set.Infinite {x : Fin n → ℝ | Matrix.mulVec (matA α) x = beta α}

/-- 第七大题 (C)：在公共假设及 `2 < n` 下，`A² ≠ 0`（`0` 为 `n` 阶零矩阵）。 -/
abbrev p7_3_stmt : Prop :=
  ∀ (n : ℕ) (α : Fin n → (Fin n → ℝ)), Hyp α → 2 < n → matA α ^ 2 ≠ 0

end

end awesome_exams.ma103.midterm.y2022_fall.p7
