module

public import awesome_exams.ma111.midterm.y2020_spring.p7.statement
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Nilpotent.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p7

public section

theorem p7 : p7_stmt := by
  intro K _ n hn N hN f
  -- `0 < n` 保证矩阵环 `Matrix (Fin n) (Fin n) K` 非平凡。
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- 标准库 `IsNilpotent`（`∃ k, X ^ k = 0`）与本题 `IsNilpotentMatrix`（`∃ k, 0 < k ∧ X ^ k = 0`）
  -- 在非平凡环上等价。
  have isNilp_iff : ∀ X : Matrix (Fin n) (Fin n) K, IsNilpotentMatrix X ↔ IsNilpotent X := by
    intro X
    constructor
    · rintro ⟨k, _, hk⟩
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        exfalso
        rw [pow_zero] at hk
        exact one_ne_zero hk
      | succ k => exact ⟨k + 1, Nat.succ_pos k, hk⟩
  rw [isNilp_iff (Polynomial.aeval N f)]
  -- 关键等式：`N * (divX f)(N) + (f.coeff 0) • 1 = f(N)`。
  have haeval :
      N * Polynomial.aeval N f.divX + f.coeff 0 • (1 : Matrix (Fin n) (Fin n) K) =
        Polynomial.aeval N f := by
    have h := congrArg (Polynomial.aeval N) (Polynomial.X_mul_divX_add f)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at h
    exact h
  -- `N` 与 `(divX f)(N)` 可交换。
  have hcommN : Commute N (Polynomial.aeval N f.divX) := by
    have h := congrArg (Polynomial.aeval N) (mul_comm (Polynomial.X : Polynomial K) f.divX)
    rw [map_mul, map_mul, Polynomial.aeval_X] at h
    exact h
  -- 因此 `N * (divX f)(N)` 幂零。
  have hNilpM : IsNilpotent (N * Polynomial.aeval N f.divX) :=
    hcommN.isNilpotent_mul_right ((isNilp_iff N).mp hN)
  -- 且 `N * (divX f)(N)` 与常数矩阵 `(f.coeff 0) • 1` 可交换。
  have hcommM : Commute (N * Polynomial.aeval N f.divX)
      (f.coeff 0 • (1 : Matrix (Fin n) (Fin n) K)) := by
    rw [← Algebra.algebraMap_eq_smul_one (f.coeff 0)]
    exact Algebra.commute_algebraMap_right (f.coeff 0) _
  constructor
  · -- 正向：若 `f(N)` 幂零，则 `f.coeff 0 = 0`（反证）。
    intro hnil
    by_contra ha
    have ha_unit : IsUnit (f.coeff 0 • (1 : Matrix (Fin n) (Fin n) K)) := by
      rw [← Algebra.algebraMap_eq_smul_one (f.coeff 0)]
      exact IsUnit.map (algebraMap K (Matrix (Fin n) (Fin n) K)) (isUnit_iff_ne_zero.mpr ha)
    have hunit : IsUnit (Polynomial.aeval N f) := by
      rw [← haeval, add_comm]
      exact hNilpM.isUnit_add_left_of_commute ha_unit hcommM
    exact hunit.not_isNilpotent hnil
  · -- 反向：若 `f.coeff 0 = 0`，则 `f(N) = N * (divX f)(N)` 幂零。
    intro ha
    rw [← haeval, ha, zero_smul, add_zero]
    exact hNilpM

end

end awesome_exams.ma111.midterm.y2020_spring.p7
