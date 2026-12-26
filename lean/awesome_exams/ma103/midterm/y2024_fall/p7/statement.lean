module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p7

@[expose] public section

/-!
# MA103 2024 秋期中 第七大题

- (a) 行空间 `C(Aᵀ)` 的基与零空间 `N(A)` 的基拼接成 `ℝⁿ` 的一组基；
- (b) `A` 满行秩（`rank A = m`）推出 `A * Aᵀ` 可逆（行列式非零）。
-/

/-- 将向量族 `v` 与 `w` 拼接为 `Fin (s + t)` 上的向量族。 -/
def concatVec {s t n : ℕ} (v : Fin s → (Fin n → ℝ)) (w : Fin t → (Fin n → ℝ))
    (i : Fin (s + t)) : Fin n → ℝ :=
  if h : i.val < s then v ⟨i.val, h⟩ else w ⟨i.val - s, by omega⟩

/-- (a) 若 `v` 是行空间 `C(Aᵀ)` 的基、`w` 是零空间 `N(A)` 的基，
则 `s + t = n`，且拼接后的向量族是 `ℝⁿ` 的一组基。 -/
abbrev p7_a_stmt : Prop :=
  ∀ (m n s t : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin s → (Fin n → ℝ))
    (w : Fin t → (Fin n → ℝ)),
    LinearIndependent ℝ v →
    Submodule.span ℝ (Set.range v) = LinearMap.range (Matrix.mulVecLin A.transpose) →
    LinearIndependent ℝ w →
    Submodule.span ℝ (Set.range w) = LinearMap.ker (Matrix.mulVecLin A) →
    s + t = n ∧
      LinearIndependent ℝ (concatVec v w) ∧
      Submodule.span ℝ (Set.range (concatVec v w)) = ⊤

/-- (b) 若实矩阵 `A` 满行秩（`rank A = m`），则 `A * Aᵀ` 可逆（`det ≠ 0`）。 -/
abbrev p7_b_stmt : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    Matrix.rank A = m → Matrix.det (A * A.transpose) ≠ 0

/-- 第七大题汇总命题。 -/
abbrev p7_stmt : Prop := p7_a_stmt ∧ p7_b_stmt

end

end awesome_exams.ma103.midterm.y2024_fall.p7
