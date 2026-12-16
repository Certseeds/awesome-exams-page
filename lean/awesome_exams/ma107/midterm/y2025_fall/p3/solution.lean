module

public import awesome_exams.ma107.midterm.y2025_fall.p3.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false

/-!
# 2025 秋 高等代数 I 期中 第 3 题：解答

依次证明：
- `p3_1`：按列约定（第 $j$ 列为 $T(b_j)$ 的 $B$-坐标）定义 $T_B$，逐列计算得
  题设显式 $4 \times 4$ 矩阵，并验证对任意 $X$，
  $\operatorname{coordB}(T(X)) = T_B\,\operatorname{coordB}(X)$；
- `p3_2`：由 $A$ 的行列式非零（具体地，$2 x_{10} = 0$、$2 x_{11} = 0$ 推出所有元素为零）
  得 $\operatorname{Ker}(T) = \{0\}$。
-/

namespace awesome_exams.ma107.midterm.y2025_fall.p3

open scoped Matrix

public section

/-! ### 辅助引理 -/

/-- 第 3(i) 题：按列约定计算出的矩阵 $T_B$ 等于题设结果。 -/
private lemma T_B_eq :
    T_B = !![2, 1, -6, 3; 0, 1, 0, -3; -1, -1, 4, 0; 0, -1, 0, 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T_B, T, basisB, matA, coordB, Matrix.mul_apply] <;>
    norm_num

/-- 第 3(i) 题：对任意 $X \in V$，$T(X)$ 的 $B$-坐标向量等于 $T_B$ 乘以 $X$ 的
$B$-坐标向量（$T_B$ 的列约定所蕴含的坐标作用性质）。 -/
private lemma coordB_T (X : V) :
    coordB (T X) =
      !![2, 1, -6, 3; 0, 1, 0, -3; -1, -1, 4, 0; 0, -1, 0, 5] *ᵥ coordB X := by
  ext i
  fin_cases i <;>
    simp [T, matA, coordB, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_two] <;>
    ring

/-- 若 $A X = 0$，则 $X = 0$。 -/
private lemma eq_zero_of_mul_eq_zero {X : V} (hX : matA * X = 0) : X = 0 := by
  have h00 : (matA * X) 0 0 = 0 := by simpa using congrFun (congrFun hX 0) 0
  have h01 : (matA * X) 0 1 = 0 := by simpa using congrFun (congrFun hX 0) 1
  have h10 : (matA * X) 1 0 = 0 := by simpa using congrFun (congrFun hX 1) 0
  have h11 : (matA * X) 1 1 = 0 := by simpa using congrFun (congrFun hX 1) 1
  simp [matA, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-! ### 各小问的证明 -/

/-- 第 3(i) 题：$T$ 在有序基 $B$ 下的矩阵表示 $T_B$ 等于题设显式矩阵，
且坐标作用满足 $\operatorname{coordB}(T(X)) = T_B\,\operatorname{coordB}(X)$。 -/
theorem p3_1 : p3_1_stmt := by
  refine ⟨T_B_eq, ?_⟩
  intro X
  rw [T_B_eq]
  exact coordB_T X

/-- 第 3(ii) 题：$T$ 的核 $\operatorname{Ker}(T) = \{0\}$，即 $AX = 0$ 仅有零解。 -/
theorem p3_2 : p3_2_stmt := by
  ext X
  change T X = 0 ↔ X = 0
  constructor
  · intro hX
    exact eq_zero_of_mul_eq_zero hX
  · intro hX
    rw [hX]
    simp [T, matA]

end

end awesome_exams.ma107.midterm.y2025_fall.p3
