module

public import awesome_exams.ma107.midterm.y2025_fall.p1.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false

/-!
# 2025 秋 高等代数 I 期中 第 1 题：解答

依次证明：
- `p1_1`：`A(a,b) X = B` 有解当且仅当 `a + 2b ≠ 0`，且此时解唯一；
- `p1_2`：`a + 2b ≠ 0` 时全部解恰为 `solVec a b`；
- `p1_3`：`A(a,b)` 可逆当且仅当 `a + 2b ≠ 0`；
- `p1_4`：`a + 2b ≠ 0` 时 `invMat a b` 为 `A(a,b)` 的逆矩阵。

计算要点：对增广矩阵作行变换（第 2 行加第 1 行，第 3 行减第 1 行的 2 倍）得
`a x₂ + 2 x₃ = 2`、`b x₂ - x₃ = -2`，消去 `x₃` 得 `(a + 2b) x₂ = -2`；
当 `a + 2b ≠ 0` 时依次回代解出 `x₂, x₃, x₁`。又 `det A(a,b) = -(a + 2b)`，
且 `A(a,b) * invMat a b = invMat a b * A(a,b) = 1` 可逐项验证。
-/

namespace awesome_exams.ma107.midterm.y2025_fall.p1

open scoped Matrix

public section

/-! ### 辅助引理 -/

/-- `A(a,b)` 的行列式为 `-(a + 2b)`。 -/
private lemma det_matA (a b : ℝ) : (matA a b).det = -(a + 2 * b) := by
  rw [Matrix.det_fin_three]
  simp [matA]
  ring

/-- 若 `X` 是 `A(a,b) X = B` 的解，则其三个分量满足增广矩阵行化简后的三条方程。 -/
private lemma coords (a b : ℝ) {X : Fin 3 → ℝ} (hX : matA a b *ᵥ X = vecB) :
    X 0 + X 2 = 1 ∧ (-X 0 + a * X 1 + X 2 = 1) ∧ (2 * X 0 + b * X 1 + X 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun hX 0
    simpa [matA, vecB, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  · have := congrFun hX 1
    simpa [matA, vecB, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  · have := congrFun hX 2
    simpa [matA, vecB, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this

/-- 由行化简后的第二、三行消去 `x₃` 得 `(a + 2b) x₂ = -2`；故有解必有 `a + 2b ≠ 0`。 -/
private lemma coord_mul (a b : ℝ) {X : Fin 3 → ℝ} (hX : matA a b *ᵥ X = vecB) :
    (a + 2 * b) * X 1 = -2 := by
  obtain ⟨h0, h1, h2⟩ := coords a b hX
  have ha : a * X 1 + 2 * X 2 = 2 := by linear_combination h1 + h0
  have hb : b * X 1 - X 2 = -2 := by linear_combination h2 - 2 * h0
  linear_combination ha + 2 * hb

/-- 当 `a + 2b ≠ 0` 时，`solVec a b` 满足 `A(a,b) X = B`。 -/
private lemma solVec_spec (a b : ℝ) (h : a + 2 * b ≠ 0) : matA a b *ᵥ solVec a b = vecB := by
  ext i
  fin_cases i <;>
    simp [matA, solVec, vecB, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp [h] <;> ring

/-- 当 `a + 2b ≠ 0` 时，`A(a,b) X = B` 的任一解都等于 `solVec a b`。 -/
private lemma eq_solVec (a b : ℝ) (h : a + 2 * b ≠ 0) {X : Fin 3 → ℝ}
    (hX : matA a b *ᵥ X = vecB) : X = solVec a b := by
  obtain ⟨h0, h1, h2⟩ := coords a b hX
  have ha : a * X 1 + 2 * X 2 = 2 := by linear_combination h1 + h0
  have hb : b * X 1 - X 2 = -2 := by linear_combination h2 - 2 * h0
  have hc : (a + 2 * b) * X 1 = -2 := by linear_combination ha + 2 * hb
  have hX1 : X 1 = (-2) / (a + 2 * b) := by
    rw [eq_div_iff h]
    linear_combination hc
  have hX2m : (a + 2 * b) * X 2 = 2 * (a + b) := by
    linear_combination -(a + 2 * b) * hb + b * hc
  have hX2 : X 2 = (2 * (a + b)) / (a + 2 * b) := by
    rw [eq_div_iff h]
    linear_combination hX2m
  have hX0 : X 0 = (-a) / (a + 2 * b) := by
    rw [eq_div_iff h]
    linear_combination (a + 2 * b) * h0 - hX2m
  ext i
  fin_cases i <;> simp [solVec, hX0, hX1, hX2]

/-- 当 `a + 2b ≠ 0` 时，`A(a,b) * invMat a b = 1`。 -/
private lemma mul_invMat (a b : ℝ) (h : a + 2 * b ≠ 0) : matA a b * invMat a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matA, invMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [h] <;> ring

/-- 当 `a + 2b ≠ 0` 时，`invMat a b * A(a,b) = 1`。 -/
private lemma invMat_mul (a b : ℝ) (h : a + 2 * b ≠ 0) : invMat a b * matA a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matA, invMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [h] <;> ring

/-! ### 各小问的证明 -/

/-- 第 1(i) 题：`A(a,b) X = B` 有解当且仅当 `a + 2b ≠ 0`，且此时解唯一。 -/
theorem p1_1 : p1_1_stmt := by
  intro a b
  constructor
  · constructor
    · rintro ⟨X, hX⟩ h0
      have hc := coord_mul a b hX
      rw [h0, zero_mul] at hc
      norm_num at hc
    · intro h
      exact ⟨solVec a b, solVec_spec a b h⟩
  · intro h
    refine ⟨solVec a b, solVec_spec a b h, ?_⟩
    intro Y hY
    exact eq_solVec a b h hY

/-- 第 1(ii) 题：`a + 2b ≠ 0` 时，方程组的全部解恰为 `solVec a b`。 -/
theorem p1_2 : p1_2_stmt := by
  intro a b h X
  constructor
  · intro hX
    exact eq_solVec a b h hX
  · intro hX
    rw [hX]
    exact solVec_spec a b h

/-- 第 1(iii) 题：`A(a,b)` 可逆当且仅当 `a + 2b ≠ 0`。 -/
theorem p1_3 : p1_3_stmt := by
  intro a b
  constructor
  · intro hu
    have hdet : IsUnit (matA a b).det := (Matrix.isUnit_iff_isUnit_det (matA a b)).mp hu
    rw [det_matA] at hdet
    intro h0
    exact (IsUnit.ne_zero hdet) (by rw [h0]; ring)
  · intro h
    exact isUnit_iff_exists.mpr ⟨invMat a b, mul_invMat a b h, invMat_mul a b h⟩

/-- 第 1(iv) 题：`a + 2b ≠ 0` 时 `invMat a b` 是 `A(a,b)` 的逆矩阵。 -/
theorem p1_4 : p1_4_stmt := by
  intro a b h
  refine ⟨⟨mul_invMat a b h, invMat_mul a b h⟩, ?_⟩
  exact Matrix.inv_eq_left_inv (invMat_mul a b h)

end

end awesome_exams.ma107.midterm.y2025_fall.p1
