module

public import awesome_exams.ma103.final.y2021_fall.p1_c.statement
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2021_fall.p1_c

open Polynomial

public section

/-- 首一 `m + 1` 次多项式 `q` 的友矩阵（最后一列为 `-q.coeff i`，次对角线为 `1`）。 -/
private def companionMat {K : Type*} [Field K] (m : ℕ) (q : Polynomial K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  fun i j =>
    if j.val = m then -q.coeff i.val
    else if i.val = j.val + 1 then 1
    else 0

private lemma companionMat_mulVec_single_lt {K : Type*} [Field K]
    (m : ℕ) (q : Polynomial K) (k : ℕ) (hk : k < m) :
    Matrix.mulVec (companionMat m q) (Pi.single ⟨k, by omega⟩ (1 : K)) =
      Pi.single ⟨k + 1, by omega⟩ (1 : K) := by
  ext i
  rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul, one_smul, Matrix.col_apply]
  unfold companionMat
  have hkm : k ≠ m := Nat.ne_of_lt hk
  simp only [hkm, ↓reduceIte]
  by_cases hi : i = ⟨k + 1, by omega⟩
  · subst hi
    simp
  · have hival : i.val ≠ k + 1 := fun h => hi (Fin.ext h)
    simp [hi, hival]

private lemma companionMat_mulVec_single_last {K : Type*} [Field K]
    (m : ℕ) (q : Polynomial K) :
    Matrix.mulVec (companionMat m q) (Pi.single ⟨m, Nat.lt_succ_self m⟩ (1 : K)) =
      fun i => -q.coeff i.val := by
  ext i
  rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul, one_smul, Matrix.col_apply]
  simp [companionMat]

private lemma companionLin_pow_e0 {K : Type*} [Field K]
    (m : ℕ) (q : Polynomial K) (k : ℕ) (hk : k ≤ m) :
    ((Matrix.mulVecLin (companionMat m q)) ^ k) (Pi.single ⟨0, Nat.zero_lt_succ m⟩ (1 : K)) =
      Pi.single ⟨k, Nat.lt_succ_of_le hk⟩ (1 : K) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih (Nat.le_of_succ_le hk)]
      exact companionMat_mulVec_single_lt m q k (Nat.lt_of_succ_le hk)

private lemma companionLin_aeval_sum_e0 {K : Type*} [Field K]
    (m : ℕ) (q r : Polynomial K) :
    Polynomial.aeval (Matrix.mulVecLin (companionMat m q))
        (∑ k ∈ Finset.range (m + 1), Polynomial.C (r.coeff k) * Polynomial.X ^ k)
        (Pi.single ⟨0, Nat.zero_lt_succ m⟩ (1 : K)) =
      fun i => r.coeff i.val := by
  rw [map_sum]
  ext i
  simp only [LinearMap.sum_apply, Finset.sum_apply, map_mul, map_pow,
    Polynomial.aeval_C, Polynomial.aeval_X]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((algebraMap K (Module.End K (Fin (m + 1) → K)) (r.coeff k) *
        (Matrix.mulVecLin (companionMat m q)) ^ k)
          (Pi.single ⟨0, Nat.zero_lt_succ m⟩ (1 : K))) i =
      if k = i.val then r.coeff i.val else 0 := by
    intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_apply_eq_comp, Module.algebraMap_end_apply,
      companionLin_pow_e0 m q k hk', Pi.smul_apply, smul_eq_mul]
    by_cases hki : k = i.val
    · subst hki
      have hfin : (⟨i.val, Nat.lt_succ_of_le hk'⟩ : Fin (m + 1)) = i := Fin.ext rfl
      simp [hfin]
    · have hfin : i ≠ ⟨k, Nat.lt_succ_of_le hk'⟩ := fun h => hki (congrArg Fin.val h).symm
      simp [hki, Pi.single_eq_of_ne hfin]
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.mem_range.mpr i.isLt]

private lemma companionLin_aeval_q_e0 {K : Type*} [Field K]
    (m : ℕ) (q : Polynomial K) (hq_monic : q.Monic) (hq_deg : q.natDegree = m + 1) :
    Polynomial.aeval (Matrix.mulVecLin (companionMat m q)) q
      (Pi.single ⟨0, Nat.zero_lt_succ m⟩ (1 : K)) = 0 := by
  have hq_split : q =
      (∑ k ∈ Finset.range (m + 1), Polynomial.C (q.coeff k) * Polynomial.X ^ k) +
        Polynomial.X ^ (m + 1) := by
    have hsum := Polynomial.as_sum_range_C_mul_X_pow q
    rw [hq_deg, Finset.sum_range_succ] at hsum
    have hlead : q.coeff (m + 1) = 1 := by
      rw [← hq_deg]
      exact hq_monic.leadingCoeff
    simpa [hlead] using hsum
  conv_lhs =>
    arg 1
    arg 2
    rw [hq_split]
  rw [map_add, LinearMap.add_apply, companionLin_aeval_sum_e0,
    map_pow, Polynomial.aeval_X, pow_succ', mul_apply_eq_comp,
    companionLin_pow_e0 m q m (le_refl m)]
  change (fun i => q.coeff i.val) +
    Matrix.mulVec (companionMat m q) (Pi.single ⟨m, Nat.lt_succ_self m⟩ 1) = 0
  rw [companionMat_mulVec_single_last]
  ext i
  simp

private lemma charpoly_companionLin {K : Type*} [Field K]
    (m : ℕ) (q : Polynomial K) (hq_monic : q.Monic) (hq_deg : q.natDegree = m + 1) :
    LinearMap.charpoly (Matrix.mulVecLin (companionMat m q)) = q := by
  let T : Module.End K (Fin (m + 1) → K) := Matrix.mulVecLin (companionMat m q)
  let r : Polynomial K := LinearMap.charpoly T - q
  have hT_deg : (LinearMap.charpoly T).natDegree = m + 1 := by
    dsimp [T]
    rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hT_monic : (LinearMap.charpoly T).Monic := LinearMap.charpoly_monic T
  have hr_coeff_ge : ∀ k, m + 1 ≤ k → r.coeff k = 0 := by
    intro k hk
    change (LinearMap.charpoly T).coeff k - q.coeff k = 0
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have h1 : (LinearMap.charpoly T).coeff (m + 1) = 1 := by
        have h := congrArg (LinearMap.charpoly T).coeff hT_deg
        rw [hT_monic.coeff_natDegree] at h
        exact h.symm
      have h2 : q.coeff (m + 1) = 1 := by
        have h := congrArg q.coeff hq_deg
        rw [hq_monic.coeff_natDegree] at h
        exact h.symm
      rw [h1, h2, sub_self]
    · have h1 : (LinearMap.charpoly T).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : q.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, h2, sub_self]
  have hr_sum : r = ∑ k ∈ Finset.range (m + 1), Polynomial.C (r.coeff k) * Polynomial.X ^ k := by
    ext k
    conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hk : k < m + 1
    · have hterm : ∀ j ∈ Finset.range (m + 1),
          (Polynomial.C (r.coeff j) * Polynomial.X ^ j).coeff k =
          if j = k then r.coeff k else 0 := by
        intro j _
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hkj : k ≠ j := Ne.symm hjk
          simp [hjk, hkj]
      rw [Finset.sum_congr rfl hterm]
      simp [Finset.mem_range.mpr hk]
    · have hge : m + 1 ≤ k := Nat.le_of_not_lt hk
      rw [hr_coeff_ge k hge]
      symm
      refine Finset.sum_eq_zero ?_
      intro j hj
      have hjlt : j < m + 1 := Finset.mem_range.mp hj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : k ≠ j := by omega
      simp [hne]
  have hr_eval : Polynomial.aeval T r (Pi.single ⟨0, Nat.zero_lt_succ m⟩ (1 : K)) = 0 := by
    change Polynomial.aeval T (LinearMap.charpoly T - q) _ = 0
    rw [map_sub, LinearMap.sub_apply, LinearMap.aeval_self_charpoly T, LinearMap.zero_apply,
      companionLin_aeval_q_e0 m q hq_monic hq_deg, sub_self]
  rw [hr_sum, companionLin_aeval_sum_e0] at hr_eval
  have hr_zero : r = 0 := by
    ext k
    by_cases hk : k < m + 1
    · exact congrFun hr_eval ⟨k, hk⟩
    · exact hr_coeff_ge k (Nat.le_of_not_lt hk)
  exact sub_eq_zero.mp hr_zero

theorem p1_c : p1_c_stmt := by
  intro K _ n p hpdeg hplead
  let a : K := (-1 : K) ^ n
  have ha2 : a * a = 1 := by
    rcases Nat.even_or_odd n with he | ho
    · have h : a = 1 := by simpa [a] using he.neg_one_pow
      rw [h, one_mul]
    · have h : a = -1 := by simpa [a] using ho.neg_one_pow
      rw [h]; ring
  have ha_ne : a ≠ 0 := by
    intro h; rw [h, zero_mul] at ha2; exact zero_ne_one ha2
  let q : Polynomial K := Polynomial.C a * p
  have hq_monic : q.Monic := by
    change (Polynomial.C a * p).leadingCoeff = 1
    rw [Polynomial.leadingCoeff_mul, hplead, Polynomial.leadingCoeff_C]
    simpa [a] using ha2
  have hq_deg : q.natDegree = n := by
    change (Polynomial.C a * p).natDegree = n
    rw [Polynomial.natDegree_C_mul ha_ne, hpdeg]
  cases n with
  | zero =>
      refine ⟨Matrix.mulVecLin (0 : Matrix (Fin 0) (Fin 0) K), ?_⟩
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
      have hp1 : p = 1 := by
        simpa [q, a] using hq1
      rw [examCharpoly, Module.finrank_fin_fun, pow_zero, Polynomial.C_1, one_mul, hp1]
      have h0_deg : (LinearMap.charpoly
          (Matrix.mulVecLin (0 : Matrix (Fin 0) (Fin 0) K))).natDegree = 0 := by
        rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) h0_deg
  | succ m =>
      refine ⟨Matrix.mulVecLin (companionMat m q), ?_⟩
      rw [examCharpoly, charpoly_companionLin m q hq_monic hq_deg, Module.finrank_fin_fun]
      change Polynomial.C a * (Polynomial.C a * p) = p
      rw [← mul_assoc, ← Polynomial.C_mul, ha2, Polynomial.C_1, one_mul]

end

end awesome_exams.ma103.final.y2021_fall.p1_c
