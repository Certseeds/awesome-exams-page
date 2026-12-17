module

public import awesome_exams.ma111.midterm.y2020_spring.p2_6.statement
-- 开发期可加其他 import，后续精简
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_6

open scoped Matrix

public section

/-- 反例中的幂零矩阵 `N = [[0, 1], [0, 0]]`（`N ^ 2 = 0`）。 -/
private def N : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- 反例中的可逆矩阵 `P = [[1, 2], [0, 1]]`（`P.det = 1`）。 -/
private def P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 0, 1]

/-- 与 `N` 相合的矩阵 `B = Pᵀ * N * P = [[0, 1], [0, 2]]`。 -/
private def B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 2]

/-- `B` 的特征向量 `v = ![1, 2]`，满足 `B *ᵥ v = 2 • v`。 -/
private def v : Fin 2 → ℂ := ![1, 2]

/-- `N ^ 2 = 0`，故 `N` 幂零。 -/
private lemma N_pow_two : N ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, N, Matrix.mul_apply, Fin.sum_univ_two]

/-- `N` 与 `B` 相合：取 `P = [[1, 2], [0, 1]]`，`P.det = 1 ≠ 0` 且
`Pᵀ * N * P = [[0, 1], [0, 2]] = B`。 -/
private lemma N_congruent_B : AreCongruent N B := by
  refine ⟨P, ?_, ?_⟩
  · simp [P, Matrix.det_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, B, P, Matrix.mul_apply, Fin.sum_univ_two]

/-- `B *ᵥ v = 2 • v`，其中 `v = ![1, 2]`。 -/
private lemma B_mulVec_v : B *ᵥ v = (2 : ℂ) • v := by
  ext i
  fin_cases i <;> simp [B, v, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]

/-- 由 `B *ᵥ v = 2 • v` 归纳得 `B ^ k *ᵥ v = 2 ^ k • v`。 -/
private lemma B_pow_mulVec_v (k : ℕ) : (B ^ k) *ᵥ v = (2 : ℂ) ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, B_mulVec_v, Matrix.mulVec_smul, ih, smul_smul]
      rw [pow_succ, mul_comm]

/-- `B` 不是幂零矩阵：若 `B ^ k = 0`，则 `0 = B ^ k *ᵥ v = 2 ^ k • v`，
取第 `0` 个分量得 `2 ^ k = 0`，与 `2 ^ k ≠ 0` 矛盾。 -/
private lemma B_not_nilpotent : ¬ IsNilpotentMatrix B := by
  rintro ⟨k, _hkpos, hk⟩
  have h0 : ((B ^ k) *ᵥ v) 0 = 0 := by
    rw [hk]
    simp
  rw [B_pow_mulVec_v k] at h0
  have hcoeff : ((2 : ℂ) ^ k • v) 0 = (2 : ℂ) ^ k := by
    simp [v]
  rw [hcoeff] at h0
  exact pow_ne_zero k (by norm_num : (2 : ℂ) ≠ 0) h0

theorem p2_6 : p2_6_stmt := by
  intro h
  have hN : IsNilpotentMatrix N := ⟨2, by norm_num, N_pow_two⟩
  exact B_not_nilpotent (h 2 N B hN N_congruent_B)

end

end awesome_exams.ma111.midterm.y2020_spring.p2_6
