module

public import awesome_exams.ma111.midterm.y2020_spring.p1_2.statement
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_2

public section

/-- `matA` 的平方为零。 -/
private lemma sq_matA {K : Type*} [Field K] :
    matA (K := K) ^ 2 = 0 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matA, Matrix.mul_apply, Fin.sum_univ_two]

/-- `matB` 的平方为零。 -/
private lemma sq_matB {K : Type*} [Field K] :
    matB (K := K) ^ 2 = 0 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matB, Matrix.mul_apply, Fin.sum_univ_two]

/-- `matA + matB` 的平方等于单位矩阵。 -/
private lemma sq_sum {K : Type*} [Field K] :
    (matA (K := K) + matB (K := K)) ^ 2 = 1 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matA, matB, Matrix.mul_apply, Fin.sum_univ_two]

/-- `matA + matB` 不是零矩阵（其 `(0,1)` 元为 `1`）。 -/
private lemma sum_ne_zero {K : Type*} [Field K] :
    matA (K := K) + matB (K := K) ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [matA, matB] at h01

/-- 域上的 `2 × 2` 矩阵环中 `1 ≠ 0`。 -/
private lemma one_ne_zero_matrix {K : Type*} [Field K] :
    (1 : Matrix (Fin 2) (Fin 2) K) ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

/-- 若 `S ^ 2 = 1` 且 `S ≠ 0`，则 `S` 不是幂零矩阵。

证明按幂次 `k` 的奇偶性分类：
- `k = 2 * m` 时 `S ^ k = (S ^ 2) ^ m = 1`；
- `k = 2 * m + 1` 时 `S ^ k = (S ^ 2) ^ m * S = S`。
两种情形都与 `S ^ k = 0` 矛盾。 -/
private lemma not_isNilpotent_of_sq_eq_one {K : Type*} [Field K]
    (S : Matrix (Fin 2) (Fin 2) K) (hS2 : S ^ 2 = 1) (hSne0 : S ≠ 0) :
    ¬ IsNilpotentMatrix S := by
  have h_even : ∀ m : ℕ, S ^ (2 * m) = 1 := by
    intro m
    rw [pow_mul, hS2, one_pow]
  rintro ⟨k, -, hk⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul] at hk
    rw [h_even m] at hk
    exact one_ne_zero_matrix hk
  · rw [pow_succ, h_even m, one_mul] at hk
    exact hSne0 hk

theorem p1_2 : p1_2_stmt := by
  intro K _
  exact ⟨⟨2, by norm_num, sq_matA⟩, ⟨2, by norm_num, sq_matB⟩,
    not_isNilpotent_of_sq_eq_one _ sq_sum sum_ne_zero⟩

end

end awesome_exams.ma111.midterm.y2020_spring.p1_2
