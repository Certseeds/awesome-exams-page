module

public import awesome_exams.ma103.final.y2022_fall.p1_3.defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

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

/-- 1-3 题（正确选项 D 并排除错项 A、B、C）：
- (D) 对任意 `n` 与任意实对称 `n × n` 矩阵 `A`，存在正交矩阵 `Q` 与实向量 `d` 使 `Qᵀ A Q = diag d`；
- 否定 (A)：存在 `n ≥ 2` 的实对称矩阵（如 `I₂`）没有 `n` 个互异实特征值；
- 否定 (B)：实对称矩阵的复特征值必为实数（虚部为 `0`）；
- 否定 (C)：存在 `n ≥ 2` 的实对称矩阵及 `n` 个线性无关特征向量并非两两正交。 -/
abbrev p1_3_stmt : Prop :=
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    Aᵀ = A →
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
        IsOrthogonal Q ∧ Qᵀ * A * Q = Matrix.diagonal d) ∧
  (∃ (n : ℕ) (_hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ),
    Aᵀ = A ∧
      ¬ ∃ (lam : Fin n → ℝ), Function.Injective lam ∧
        ∀ i : Fin n, ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = lam i • v) ∧
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    Aᵀ = A →
      ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 →
        A.map Complex.ofReal *ᵥ v = μ • v → μ.im = 0) ∧
  (∃ (n : ℕ) (_hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
      (vs : Fin n → (Fin n → ℝ)) (lams : Fin n → ℝ),
    Aᵀ = A ∧ LinearIndependent ℝ vs ∧
      (∀ i : Fin n, A *ᵥ vs i = lams i • vs i) ∧
      ∃ i j : Fin n, i ≠ j ∧ dotProduct (vs i) (vs j) ≠ 0)

end

end awesome_exams.ma103.final.y2022_fall.p1_3
