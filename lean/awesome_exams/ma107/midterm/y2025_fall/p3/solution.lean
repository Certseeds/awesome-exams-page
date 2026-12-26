module

public import awesome_exams.ma107.midterm.y2025_fall.p3.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false

/-!
# 2025 秋 高等代数 I 期中 第 3 题：解答

依次证明：
- `p3_1`：构造与 `basisB` 对应的坐标线性同构并由此得到 `Module.Basis (Fin 4) ℝ V`，
  验证 `b i = basisB i` 且 `LinearMap.toMatrix b b T` 等于目标 $4 \times 4$ 矩阵；
- `p3_2`：证明 $AX = 0 \implies X = 0$，从而 `LinearMap.ker T = ⊥`。
-/

namespace awesome_exams.ma107.midterm.y2025_fall.p3

open scoped Matrix

public section

/-- 证明用：向量空间 $V$ 到基 $B$ 坐标空间 $\mathbb{R}^4$ 的线性同构。 -/
private def coordEquivB : V ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun X := ![X 0 0 - X 0 1 - X 1 0, X 0 1, X 1 0, X 1 1]
  invFun c := !![c 0 + c 1 + c 2, c 1; c 2, c 3]
  map_add' X Y := by
    ext i
    fin_cases i <;> simp
    ring
  map_smul' r X := by
    ext i
    fin_cases i <;> simp
    ring
  left_inv X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  right_inv c := by
    ext i
    fin_cases i <;> simp
    ring

/-- 由坐标同构构造的有序基 $B$。 -/
private noncomputable def bB : Module.Basis (Fin 4) ℝ V :=
  Module.Basis.ofEquivFun coordEquivB

private lemma bB_apply (i : Fin 4) : bB i = basisB i := by
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [bB, coordEquivB, basisB]

/-- 若 $A X = 0$，则 $X = 0$。 -/
private lemma eq_zero_of_mul_eq_zero {X : V} (hX : matA * X = 0) : X = 0 := by
  have h00 : (matA * X) 0 0 = 0 := by simpa using congrFun (congrFun hX 0) 0
  have h01 : (matA * X) 0 1 = 0 := by simpa using congrFun (congrFun hX 0) 1
  have h10 : (matA * X) 1 0 = 0 := by simpa using congrFun (congrFun hX 1) 0
  have h11 : (matA * X) 1 1 = 0 := by simpa using congrFun (congrFun hX 1) 1
  simp [matA, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- 第 3(i) 题：`basisB` 构成有序基且 `T` 在该基下的矩阵表示等于目标 $4 \times 4$ 矩阵。 -/
theorem p3_1 : p3_1_stmt := by
  refine ⟨bB, bB_apply, ?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply, bB_apply]
  change (coordEquivB (matA * basisB j)) i = _
  fin_cases i <;> fin_cases j <;>
    simp [coordEquivB, matA, basisB] <;>
    norm_num

/-- 第 3(ii) 题：`LinearMap.ker T = ⊥`。 -/
theorem p3_2 : p3_2_stmt := by
  unfold p3_2_stmt
  rw [Submodule.eq_bot_iff]
  intro X hX
  exact eq_zero_of_mul_eq_zero hX

end

end awesome_exams.ma107.midterm.y2025_fall.p3
