module

public import awesome_exams.ma111.midterm.y2022_spring.p2_b.statement

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

open Polynomial Matrix

namespace awesome_exams.ma111.midterm.y2022_spring.p2_b

public section

/-- 关键零化恒等式：对 `A = matrixA n K`，`(X + 1)(X - ((n : K) - 1))` 零化 `A`。
记 `J` 为全 `1` 矩阵，则 `A = J - 1`、`A + 1 = J`、
`A - ((n : K) - 1) • 1 = J - (n : K) • 1`，且 `J * J = (n : K) • J`，故
`(A + 1)(A - ((n : K) - 1) • 1) = J * (J - (n : K) • 1) = 0`。 -/
private lemma matrixA_aeval_quad (K : Type*) [Field K] (n : ℕ) :
    aeval (matrixA n K) ((X + 1) * (X - C ((n : K) - 1))) = 0 := by
  let J : Matrix (Fin n) (Fin n) K := Matrix.of fun _ _ => 1
  have hA : matrixA n K = J - 1 := by
    ext i j
    by_cases h : i = j <;> simp [matrixA, J, h]
  have hA1 : matrixA n K + 1 = J := by
    rw [hA, sub_add_cancel]
  have hA2 : matrixA n K - ((n : K) - 1) • (1 : Matrix (Fin n) (Fin n) K) =
      J - (n : K) • 1 := by
    rw [hA, sub_sub]
    congr 1
    have hstep : (1 : Matrix (Fin n) (Fin n) K) + ((n : K) - 1) • 1 = (n : K) • 1 := by
      have h := add_smul (1 : K) ((n : K) - 1) (1 : Matrix (Fin n) (Fin n) K)
      rw [one_smul] at h
      rw [← h]
      congr 1
      ring
    exact hstep
  have hJJ : J * J = (n : K) • J := by
    ext i j
    simp [J, Matrix.mul_apply, Finset.sum_const, nsmul_eq_mul]
  have hprod : (matrixA n K + 1) * (matrixA n K - ((n : K) - 1) • 1) = 0 := by
    rw [hA1, hA2, Matrix.mul_sub, hJJ, Matrix.mul_smul, Matrix.mul_one, sub_self]
  have hmap : aeval (matrixA n K) ((X + 1) * (X - C ((n : K) - 1)))
      = (matrixA n K + 1) * (matrixA n K - ((n : K) - 1) • 1) := by
    simp only [map_mul, map_sub, map_add, map_one, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, sub_smul, one_smul]
  rw [hmap, hprod]

/-- `n = 1` 时 `matrixA 1 K` 是 `1 × 1` 零矩阵。 -/
private lemma matrixA_one_eq_zero (K : Type*) [Field K] : matrixA 1 K = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [matrixA]

/-- **第 2 题 (2-B)**：对角元 `0`、非对角元 `1` 的 `n × n` 矩阵的最小多项式。

`n = 1` 时 `A = 0`，最小多项式为 `X`；`n ≥ 2` 时 `A = J - 1`，最小多项式为
`(X + 1) * (X - C ((n : K) - 1))`。 -/
theorem p2_b : p2_b_stmt := by
  intro K _ n hn
  by_cases hn1 : n = 1
  · -- `n = 1`：`A = 0`，故最小多项式为 `X`。
    rw [ite_eq_left hn1]
    subst hn1
    rw [matrixA_one_eq_zero K, minpoly.zero]
  · -- `n ≥ 2`：`A = J - 1`，最小多项式为 `(X + 1)(X - ((n : K) - 1))`。
    rw [ite_eq_right hn1]
    have hn2 : 2 ≤ n := by omega
    set A : Matrix (Fin n) (Fin n) K := matrixA n K with hAdef
    set p : K[X] := (X + 1) * (X - C ((n : K) - 1)) with hpdef
    change minpoly K A = p
    -- 矩阵代数非平凡，因为 `n ≥ 2`（`Fin n` 非空）。
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hint : IsIntegral K A := Matrix.isIntegral A
    have hmin_monic : (minpoly K A).Monic := minpoly.monic hint
    have hmin_ne : minpoly K A ≠ 0 := hmin_monic.ne_zero
    -- `p` 零化 `A`，故 `minpoly K A ∣ p`。
    have haeval : aeval A p = 0 := by
      rw [hpdef]
      exact matrixA_aeval_quad K n
    have hdvd : minpoly K A ∣ p := minpoly.dvd K A haeval
    -- `p` 首一且次数为 `2`。
    have hp_monic : p.Monic := by
      rw [hpdef]
      apply Monic.mul
      · simpa using monic_X_add_C (1 : K)
      · exact monic_X_sub_C _
    have hp_ne : p ≠ 0 := hp_monic.ne_zero
    have hp_natDegree : p.natDegree = 2 := by
      rw [hpdef]
      have h1 : (X + 1 : K[X]) ≠ 0 := by
        simpa using (monic_X_add_C (1 : K)).ne_zero
      have h2 : (X - C ((n : K) - 1) : K[X]) ≠ 0 := (monic_X_sub_C _).ne_zero
      rw [natDegree_mul h1 h2]
      have e1 : (X + 1 : K[X]).natDegree = 1 := by
        simp
      rw [e1, natDegree_X_sub_C]
    -- 次数上界：`natDegree (minpoly K A) ≤ 2`。
    have hle2 : (minpoly K A).natDegree ≤ 2 := by
      calc (minpoly K A).natDegree ≤ p.natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd hp_ne
        _ = 2 := hp_natDegree
    -- 指标 `0` 与 `1`。
    let i0 : Fin n := ⟨0, hn⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hne01 : i0 ≠ i1 := by
      intro h
      have hval : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    -- 次数不能为 `0`（最小多项式非零且首一）。
    have hdeg_ne_zero : (minpoly K A).natDegree ≠ 0 := by
      have hpos : 0 < (minpoly K A).natDegree := minpoly.natDegree_pos hint
      omega
    -- 次数不能为 `1`：否则 `A` 为标量矩阵，与 `A 0 1 = 1` 矛盾。
    have hdeg_ne_one : (minpoly K A).natDegree ≠ 1 := by
      intro h1
      have hdeg1 : (minpoly K A).degree = 1 := by
        rw [Polynomial.degree_eq_natDegree hmin_ne, h1]
        norm_num
      have hmem : A ∈ (algebraMap K (Matrix (Fin n) (Fin n) K)).range :=
        minpoly.mem_range_of_degree_eq_one K A hdeg1
      obtain ⟨c, hc⟩ := hmem
      have hc' : c • (1 : Matrix (Fin n) (Fin n) K) = A := by
        rw [← hc, Algebra.algebraMap_eq_smul_one]
      have h01 := congrFun (congrFun hc' i0) i1
      have hL : (c • (1 : Matrix (Fin n) (Fin n) K)) i0 i1 = 0 := by
        simp [i0, i1, hne01]
      have hR : A i0 i1 = 1 := by
        rw [hAdef]
        simp [matrixA, i0, i1, hne01]
      rw [hL, hR] at h01
      exact zero_ne_one h01
    -- 综上 `natDegree (minpoly K A) = 2`。
    have hdeg2 : (minpoly K A).natDegree = 2 := by
      have hpos : 0 < (minpoly K A).natDegree := Nat.pos_of_ne_zero hdeg_ne_zero
      omega
    -- 首一同次数且整除，故相等。
    have hp_eq : p = minpoly K A := by
      apply eq_of_monic_of_dvd_of_natDegree_le hmin_monic hp_monic hdvd
      rw [hp_natDegree, hdeg2]
    exact hp_eq.symm

end

end awesome_exams.ma111.midterm.y2022_spring.p2_b
