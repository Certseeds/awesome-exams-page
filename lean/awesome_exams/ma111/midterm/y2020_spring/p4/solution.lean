module

public import awesome_exams.ma111.midterm.y2020_spring.p4.statement
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.dupNamespace false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.flexible false
set_option maxHeartbeats 8000000

open Polynomial Matrix Module

namespace awesome_exams.ma111.midterm.y2020_spring.p4

open scoped Matrix

public section

/-! ## Auxiliary definitions and candidate computations -/

/-- `candK i` 是 `candidate i` 的特征多项式 `X ^ k (X - 1) ^ (5 - k)` 中 `X` 的指数，
即 `candidate i` 的 `0` 特征值 Jordan 块的总大小。 -/
private def candK : Fin 8 → ℕ := ![1, 1, 2, 3, 2, 3, 4, 4]

private lemma candidate_upper (i : Fin 8) : (candidate i).IsUpperTriangular := by
  intro a b hab
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [candidate]

private lemma candidate_charpoly (i : Fin 8) :
    (candidate i).charpoly = (X : ℂ[X]) ^ (candK i) * (X - 1) ^ (5 - candK i) := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (candidate_upper i), Fin.prod_univ_five]
  fin_cases i <;> norm_num [candidate, candK] <;>
    first | (left; ring) | (left; trivial) | ring

private lemma candK_pos (i : Fin 8) : 1 ≤ candK i := by fin_cases i <;> simp [candK]
private lemma candK_le (i : Fin 8) : candK i ≤ 4 := by fin_cases i <;> simp [candK]

private lemma candidate_root_iff (i : Fin 8) (x : ℂ) :
    (candidate i).charpoly.IsRoot x ↔ x = 0 ∨ x = 1 := by
  rw [candidate_charpoly i]
  simp only [Polynomial.IsRoot, eval_mul, eval_pow, eval_sub, eval_X, eval_one]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · left
      exact (pow_eq_zero_iff (by have := candK_pos i; omega : candK i ≠ 0)).mp h1
    · right
      have h3 := (pow_eq_zero_iff (by have := candK_le i; omega : 5 - candK i ≠ 0)).mp h2
      exact sub_eq_zero.mp h3
  · rintro (rfl | rfl)
    · rw [show (0 : ℂ) ^ candK i = 0 from zero_pow (by have := candK_pos i; omega)]
      simp
    · rw [show ((1 : ℂ) - 1) = 0 by ring,
        show (0 : ℂ) ^ (5 - candK i) = 0 from zero_pow (by have := candK_le i; omega)]
      simp

private lemma candidate_p1_zero (i : Fin 8) (hi : (i : ℕ) < 4) :
    (candidate i) * (candidate i - 1) ^ 2 = 0 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp_all [candidate, Matrix.mul_apply, Fin.sum_univ_five, pow_two]

private lemma candidate_p2_zero (i : Fin 8) (hi : 4 ≤ (i : ℕ)) :
    (candidate i) ^ 2 * (candidate i - 1) = 0 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp_all [candidate, Matrix.mul_apply, Fin.sum_univ_five, pow_two]

private lemma aeval_X_mul_X_sub_one_sq (M : Matrix (Fin 5) (Fin 5) ℂ) :
    aeval M ((X : ℂ[X]) * (X - 1) ^ 2) = M * (M - 1) ^ 2 := by
  simp [map_mul, map_pow, map_sub, aeval_X]

private lemma aeval_X_sq_mul_X_sub_one (M : Matrix (Fin 5) (Fin 5) ℂ) :
    aeval M ((X : ℂ[X]) ^ 2 * (X - 1)) = M ^ 2 * (M - 1) := by
  simp [map_mul, map_pow, map_sub, aeval_X]

private lemma aeval_X_mul_X_sub_one (M : Matrix (Fin 5) (Fin 5) ℂ) :
    aeval M ((X : ℂ[X]) * (X - 1)) = M * (M - 1) := by
  simp [map_mul, map_sub, aeval_X]

private lemma natDegree_X_mul_X_sub_one_sq :
    ((X : ℂ[X]) * (X - 1) ^ 2).natDegree = 3 := by
  rw [show (X - 1 : ℂ[X]) = X - C 1 by simp,
    natDegree_mul X_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero 1)), natDegree_X, natDegree_pow,
    natDegree_X_sub_C]

private lemma natDegree_X_sq_mul_X_sub_one :
    ((X : ℂ[X]) ^ 2 * (X - 1)).natDegree = 3 := by
  rw [show (X - 1 : ℂ[X]) = X - C 1 by simp,
    natDegree_mul (pow_ne_zero 2 X_ne_zero) (X_sub_C_ne_zero 1), natDegree_pow, natDegree_X,
    natDegree_X_sub_C]

private lemma minpoly_isRoot_of_charpoly_isRoot (M : Matrix (Fin 5) (Fin 5) ℂ) {a : ℂ}
    (h : M.charpoly.IsRoot a) : (minpoly ℂ M).IsRoot a := by
  have hch : (Matrix.toLin' M).charpoly = M.charpoly := Matrix.charpoly_toLin' M
  have heig : Module.End.HasEigenvalue (Matrix.toLin' M) a :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly (Matrix.toLin' M) a).mpr (by rw [hch]; exact h)
  have hmin : (minpoly ℂ (Matrix.toLin' M)).IsRoot a :=
    (Module.End.hasEigenvalue_iff_isRoot (f := Matrix.toLin' M) (μ := a)).mp heig
  rwa [Matrix.minpoly_toLin'] at hmin

private lemma X_mul_X_sub_one_dvd_of_isRoot_zero_one {m : ℂ[X]} (h0 : m.IsRoot 0) (h1 : m.IsRoot 1) :
    X * (X - 1) ∣ m := by
  have hX : X ∣ m := by
    have h := (Polynomial.dvd_iff_isRoot (p := m) (a := 0)).mpr h0
    simpa using h
  obtain ⟨q, rfl⟩ := hX
  have hq1 : q.IsRoot 1 := by
    have := h1
    rw [Polynomial.IsRoot, eval_mul, eval_X] at this
    simpa using this
  obtain ⟨r, rfl⟩ := (Polynomial.dvd_iff_isRoot (p := q) (a := 1)).mpr hq1
  refine ⟨r, ?_⟩
  rw [show (X - C 1 : ℂ[X]) = X - 1 by simp]
  ring

private lemma minpoly_natDegree_eq_three (M : Matrix (Fin 5) (Fin 5) ℂ)
    (h0 : M.charpoly.IsRoot 0) (h1 : M.charpoly.IsRoot 1)
    (p : ℂ[X]) (hpdeg : p.natDegree = 3) (hpzero : aeval M p = 0)
    (hnot : aeval M ((X : ℂ[X]) * (X - 1)) ≠ 0) :
    (minpoly ℂ M).natDegree = 3 := by
  set m := minpoly ℂ M with hm
  have hmonic : m.Monic := minpoly.monic (Matrix.isIntegral (R := ℂ) M)
  have hm0 : m.IsRoot 0 := minpoly_isRoot_of_charpoly_isRoot M h0
  have hm1 : m.IsRoot 1 := minpoly_isRoot_of_charpoly_isRoot M h1
  have hdvd : m ∣ p := minpoly.dvd ℂ M hpzero
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp] at hpdeg
    simp at hpdeg
  have hle3 : m.natDegree ≤ 3 := by
    have := Polynomial.natDegree_le_of_dvd hdvd hp0
    omega
  have hdvd2 : X * (X - 1) ∣ m := X_mul_X_sub_one_dvd_of_isRoot_zero_one hm0 hm1
  have hge2 : 2 ≤ m.natDegree := by
    have h := Polynomial.natDegree_le_of_dvd hdvd2 hmonic.ne_zero
    have hdeg : ((X : ℂ[X]) * (X - 1)).natDegree = 2 := by
      rw [show (X - 1 : ℂ[X]) = X - C 1 by simp,
        natDegree_mul X_ne_zero (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C]
    omega
  have hne2 : m.natDegree ≠ 2 := by
    intro h2
    have hmon : ((X : ℂ[X]) * (X - 1)).Monic := by
      simpa using (monic_X (R := ℂ)).mul (monic_X_sub_C (1 : ℂ))
    have hdeg2 : ((X : ℂ[X]) * (X - 1)).natDegree = 2 := by
      rw [show (X - 1 : ℂ[X]) = X - C 1 by simp,
        natDegree_mul X_ne_zero (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C]
    have hdeg : m.natDegree ≤ ((X : ℂ[X]) * (X - 1)).natDegree := by omega
    have hm_eq : m = X * (X - 1) :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon hmonic hdvd2 hdeg
    have hzero : aeval M ((X : ℂ[X]) * (X - 1)) = 0 := by
      have hmin := minpoly.aeval ℂ M
      rw [← hm] at hmin
      rw [hm_eq] at hmin
      exact hmin
    exact hnot hzero
  omega

private lemma matrix_mul_sub_one_ne_zero_of_entry (M : Matrix (Fin 5) (Fin 5) ℂ)
    (a b : Fin 5) (c : ℂ) (hc : c ≠ 0) (h : (M * (M - 1)) a b = c) :
    aeval M ((X : ℂ[X]) * (X - 1)) ≠ 0 := by
  rw [aeval_X_mul_X_sub_one]
  intro hzero
  have h0 : (M * (M - 1)) a b = 0 := by rw [hzero]; simp
  rw [h] at h0
  exact hc h0

private lemma candidate_A_mul_A_sub_one_ne_zero (i : Fin 8) :
    aeval (candidate i) ((X : ℂ[X]) * (X - 1)) ≠ 0 := by
  fin_cases i
  · exact matrix_mul_sub_one_ne_zero_of_entry (candidate 0) 1 2 1 one_ne_zero (by
      simp [candidate, Matrix.mul_apply, Fin.sum_univ_five])
  · exact matrix_mul_sub_one_ne_zero_of_entry (candidate 1) 1 2 1 one_ne_zero (by
      simp [candidate, Matrix.mul_apply, Fin.sum_univ_five])
  · exact matrix_mul_sub_one_ne_zero_of_entry (candidate 2) 2 3 1 one_ne_zero (by
      simp [candidate, Matrix.mul_apply, Fin.sum_univ_five])
  · exact matrix_mul_sub_one_ne_zero_of_entry (candidate 3) 3 4 1 one_ne_zero (by
      simp [candidate, Matrix.mul_apply, Fin.sum_univ_five])
  · exact matrix_mul_sub_one_ne_zero_of_entry (candidate 4) 0 1 (-1) (by norm_num) (by
      simp [candidate, Matrix.mul_apply, Fin.sum_univ_five])
  · exact matrix_mul_sub_one_ne_zero_of_entry (candidate 5) 0 1 (-1) (by norm_num) (by
      simp [candidate, Matrix.mul_apply, Fin.sum_univ_five])
  · exact matrix_mul_sub_one_ne_zero_of_entry (candidate 6) 0 1 (-1) (by norm_num) (by
      simp [candidate, Matrix.mul_apply, Fin.sum_univ_five])
  · exact matrix_mul_sub_one_ne_zero_of_entry (candidate 7) 0 1 (-1) (by norm_num) (by
      simp [candidate, Matrix.mul_apply, Fin.sum_univ_five])

/-- **第 4 题 (1)**：`8` 个候选 Jordan 标准形都满足题面条件。 -/
theorem p4_1 : ∀ i : Fin 8, Admissible (candidate i) := by
  intro i
  refine ⟨(candidate_root_iff i 0).mpr (Or.inl rfl), (candidate_root_iff i 1).mpr (Or.inr rfl),
    fun x hx => (candidate_root_iff i x).mp hx, ?_⟩
  by_cases hi : (i : ℕ) < 4
  · have hzero : aeval (candidate i) ((X : ℂ[X]) * (X - 1) ^ 2) = 0 := by
      rw [aeval_X_mul_X_sub_one_sq]; exact candidate_p1_zero i hi
    exact minpoly_natDegree_eq_three (candidate i)
      ((candidate_root_iff i 0).mpr (Or.inl rfl)) ((candidate_root_iff i 1).mpr (Or.inr rfl))
      ((X : ℂ[X]) * (X - 1) ^ 2) natDegree_X_mul_X_sub_one_sq hzero
      (candidate_A_mul_A_sub_one_ne_zero i)
  · have hi' : 4 ≤ (i : ℕ) := by omega
    have hzero : aeval (candidate i) ((X : ℂ[X]) ^ 2 * (X - 1)) = 0 := by
      rw [aeval_X_sq_mul_X_sub_one]; exact candidate_p2_zero i hi'
    exact minpoly_natDegree_eq_three (candidate i)
      ((candidate_root_iff i 0).mpr (Or.inl rfl)) ((candidate_root_iff i 1).mpr (Or.inr rfl))
      ((X : ℂ[X]) ^ 2 * (X - 1)) natDegree_X_sq_mul_X_sub_one hzero
      (candidate_A_mul_A_sub_one_ne_zero i)

/-! ## Similarity invariants and candidate rank computations -/

private lemma candidate_rootMultiplicity_zero (i : Fin 8) :
    (candidate i).charpoly.rootMultiplicity 0 = candK i := by
  rw [candidate_charpoly i]
  have h0 : ((X : ℂ[X]) ^ candK i) ≠ 0 := pow_ne_zero _ X_ne_zero
  have h1 : ((X - 1 : ℂ[X]) ^ (5 - candK i)) ≠ 0 := by
    rw [show (X - 1 : ℂ[X]) = X - C 1 by simp]
    exact pow_ne_zero _ (X_sub_C_ne_zero 1)
  have hA : ((X : ℂ[X]) ^ candK i).rootMultiplicity 0 = candK i := by
    rw [show (X : ℂ[X]) = X - C 0 by simp, rootMultiplicity_X_sub_C_pow]
  have hB : ((X - 1 : ℂ[X]) ^ (5 - candK i)).rootMultiplicity 0 = 0 := by
    apply rootMultiplicity_eq_zero
    rw [Polynomial.IsRoot, eval_pow, eval_sub, eval_X, eval_one]
    exact pow_ne_zero _ (by norm_num)
  rw [rootMultiplicity_mul (mul_ne_zero h0 h1), hA, hB, add_zero]

private def coordSpan (S : Finset (Fin 5)) : Submodule ℂ (Fin 5 → ℂ) :=
  Submodule.span ℂ (Set.range (fun i : S => Pi.single (i : Fin 5) (1 : ℂ)))

private lemma mem_coordSpan_iff (S : Finset (Fin 5)) (x : Fin 5 → ℂ) :
    x ∈ coordSpan S ↔ ∀ i, i ∉ S → x i = 0 := by
  constructor
  · intro hx i hi
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        have hji : i ≠ (j : Fin 5) := fun h => hi (h ▸ j.2)
        simp [hji]
    | zero => simp
    | add u v _ _ hu hv => simp [hu, hv]
    | smul a u _ hu => simp [hu]
  · intro hx
    have hsum : x = ∑ i : S, x (i : Fin 5) • Pi.single (i : Fin 5) (1 : ℂ) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k ∈ S
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro b _ hb
          have hbk : k ≠ (b : Fin 5) := fun h => hb (Subtype.ext h.symm)
          simp [hbk]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · rw [hx k hk]
        symm
        apply Finset.sum_eq_zero
        intro i _
        have hik : k ≠ (i : Fin 5) := fun h => hk (h ▸ i.2)
        simp [hik]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma finrank_coordSpan (S : Finset (Fin 5)) : finrank ℂ (coordSpan S) = S.card := by
  have hli : LinearIndependent ℂ (fun i : S => (Pi.single (i : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrFun hg (i : Fin 5)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [Finset.sum_eq_single i] at h
    · rwa [Pi.single_eq_same, mul_one] at h
    · intro b _ hb
      have hb' : (i : Fin 5) ≠ (b : Fin 5) := fun hh => hb (Subtype.ext hh.symm)
      simp [hb']
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  rw [coordSpan, finrank_span_eq_card hli]
  simp

private lemma rank_eq_of_col_span (M : Matrix (Fin 5) (Fin 5) ℂ) (S : Finset (Fin 5))
    (hspan : Submodule.span ℂ (Set.range M.col) = coordSpan S) : M.rank = S.card := by
  rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_coordSpan]

private lemma rank_sub_one_zero : (candidate 0 - 1).rank = 3 := by
  rw [rank_eq_of_col_span (candidate 0 - 1) ({0, 1, 3} : Finset (Fin 5)) ?_]
  · norm_num
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change (candidate 0 - 1).col j ∈ coordSpan ({0, 1, 3} : Finset (Fin 5))
    rw [mem_coordSpan_iff]
    intro i hi
    fin_cases i <;> fin_cases j <;> simp_all [candidate, Matrix.col_apply]
  · rw [coordSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 0 - 1).col)
      rw [show (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) =
          (-1 : ℂ) • (candidate 0 - 1).col 0 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · change (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 0 - 1).col)
      rw [show (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 0 - 1).col 2 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨2, rfl⟩
    · change (Pi.single (3 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 0 - 1).col)
      rw [show (Pi.single (3 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 0 - 1).col 4 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨4, rfl⟩

private lemma rank_sub_one_one : (candidate 1 - 1).rank = 2 := by
  rw [rank_eq_of_col_span (candidate 1 - 1) ({0, 1} : Finset (Fin 5)) ?_]
  · norm_num
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change (candidate 1 - 1).col j ∈ coordSpan ({0, 1} : Finset (Fin 5))
    rw [mem_coordSpan_iff]
    intro i hi
    fin_cases i <;> fin_cases j <;> simp_all [candidate, Matrix.col_apply]
  · rw [coordSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 1 - 1).col)
      rw [show (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) =
          (-1 : ℂ) • (candidate 1 - 1).col 0 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · change (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 1 - 1).col)
      rw [show (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 1 - 1).col 2 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨2, rfl⟩

private lemma rank_two : (candidate 2).rank = 3 := by
  rw [rank_eq_of_col_span (candidate 2) ({2, 3, 4} : Finset (Fin 5)) ?_]
  · norm_num
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change (candidate 2).col j ∈ coordSpan ({2, 3, 4} : Finset (Fin 5))
    rw [mem_coordSpan_iff]
    intro i hi
    fin_cases i <;> fin_cases j <;> simp_all [candidate, Matrix.col_apply]
  · rw [coordSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change (Pi.single (2 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 2).col)
      rw [show (Pi.single (2 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 2).col 2 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨2, rfl⟩
    · change (Pi.single (3 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 2).col)
      have h3 : (Pi.single (3 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) =
          (candidate 2).col 3 - (candidate 2).col 2 := by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]
      rw [h3]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨3, rfl⟩) (Submodule.subset_span ⟨2, rfl⟩)
    · change (Pi.single (4 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 2).col)
      rw [show (Pi.single (4 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 2).col 4 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨4, rfl⟩

private lemma rank_three : (candidate 3).rank = 2 := by
  rw [rank_eq_of_col_span (candidate 3) ({3, 4} : Finset (Fin 5)) ?_]
  · norm_num
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change (candidate 3).col j ∈ coordSpan ({3, 4} : Finset (Fin 5))
    rw [mem_coordSpan_iff]
    intro i hi
    fin_cases i <;> fin_cases j <;> simp_all [candidate, Matrix.col_apply]
  · rw [coordSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change (Pi.single (3 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 3).col)
      rw [show (Pi.single (3 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 3).col 3 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨3, rfl⟩
    · change (Pi.single (4 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 3).col)
      have h4 : (Pi.single (4 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) =
          (candidate 3).col 4 - (candidate 3).col 3 := by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]
      rw [h4]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨4, rfl⟩) (Submodule.subset_span ⟨3, rfl⟩)

private lemma rank_four : (candidate 4).rank = 4 := by
  rw [rank_eq_of_col_span (candidate 4) ({0, 2, 3, 4} : Finset (Fin 5)) ?_]
  · norm_num
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change (candidate 4).col j ∈ coordSpan ({0, 2, 3, 4} : Finset (Fin 5))
    rw [mem_coordSpan_iff]
    intro i hi
    fin_cases i <;> fin_cases j <;> simp_all [candidate, Matrix.col_apply]
  · rw [coordSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 4).col)
      rw [show (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 4).col 1 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨1, rfl⟩
    · change (Pi.single (2 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 4).col)
      rw [show (Pi.single (2 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 4).col 2 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨2, rfl⟩
    · change (Pi.single (3 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 4).col)
      rw [show (Pi.single (3 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 4).col 3 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨3, rfl⟩
    · change (Pi.single (4 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 4).col)
      rw [show (Pi.single (4 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 4).col 4 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨4, rfl⟩

private lemma rank_five : (candidate 5).rank = 3 := by
  rw [rank_eq_of_col_span (candidate 5) ({0, 3, 4} : Finset (Fin 5)) ?_]
  · norm_num
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change (candidate 5).col j ∈ coordSpan ({0, 3, 4} : Finset (Fin 5))
    rw [mem_coordSpan_iff]
    intro i hi
    fin_cases i <;> fin_cases j <;> simp_all [candidate, Matrix.col_apply]
  · rw [coordSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 5).col)
      rw [show (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 5).col 1 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨1, rfl⟩
    · change (Pi.single (3 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 5).col)
      rw [show (Pi.single (3 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 5).col 3 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨3, rfl⟩
    · change (Pi.single (4 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 5).col)
      rw [show (Pi.single (4 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 5).col 4 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨4, rfl⟩

private lemma rank_six : (candidate 6).rank = 3 := by
  rw [rank_eq_of_col_span (candidate 6) ({0, 2, 4} : Finset (Fin 5)) ?_]
  · norm_num
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change (candidate 6).col j ∈ coordSpan ({0, 2, 4} : Finset (Fin 5))
    rw [mem_coordSpan_iff]
    intro i hi
    fin_cases i <;> fin_cases j <;> simp_all [candidate, Matrix.col_apply]
  · rw [coordSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 6).col)
      rw [show (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 6).col 1 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨1, rfl⟩
    · change (Pi.single (2 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 6).col)
      rw [show (Pi.single (2 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 6).col 3 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨3, rfl⟩
    · change (Pi.single (4 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 6).col)
      rw [show (Pi.single (4 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 6).col 4 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨4, rfl⟩

private lemma rank_seven : (candidate 7).rank = 2 := by
  rw [rank_eq_of_col_span (candidate 7) ({0, 4} : Finset (Fin 5)) ?_]
  · norm_num
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change (candidate 7).col j ∈ coordSpan ({0, 4} : Finset (Fin 5))
    rw [mem_coordSpan_iff]
    intro i hi
    fin_cases i <;> fin_cases j <;> simp_all [candidate, Matrix.col_apply]
  · rw [coordSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 7).col)
      rw [show (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 7).col 1 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨1, rfl⟩
    · change (Pi.single (4 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) ∈
        Submodule.span ℂ (Set.range (candidate 7).col)
      rw [show (Pi.single (4 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = (candidate 7).col 4 by
        ext k; fin_cases k <;> simp [candidate, Matrix.col_apply]]
      exact Submodule.subset_span ⟨4, rfl⟩

private lemma rank_eq_of_areSimilar {A B : Matrix (Fin 5) (Fin 5) ℂ} (h : AreSimilar A B) :
    A.rank = B.rank := by
  obtain ⟨P, hP, hAP⟩ := h
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  calc A.rank = (A * P).rank := (Matrix.rank_mul_eq_left_of_isUnit_det P A hPunit).symm
    _ = (P * B).rank := by rw [hAP]
    _ = B.rank := Matrix.rank_mul_eq_right_of_isUnit_det P B hPunit

private lemma rank_sub_one_eq_of_areSimilar {A B : Matrix (Fin 5) (Fin 5) ℂ}
    (h : AreSimilar A B) : (A - 1).rank = (B - 1).rank := by
  obtain ⟨P, hP, hAP⟩ := h
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hsub : (A - 1) * P = P * (B - 1) := by
    rw [sub_mul, mul_sub, hAP]
    simp
  calc (A - 1).rank = ((A - 1) * P).rank :=
        (Matrix.rank_mul_eq_left_of_isUnit_det P (A - 1) hPunit).symm
    _ = (P * (B - 1)).rank := by rw [hsub]
    _ = (B - 1).rank := Matrix.rank_mul_eq_right_of_isUnit_det P (B - 1) hPunit

/-- **第 4 题 (2)**：`8` 个候选两两不相似。 -/
theorem p4_2 : ∀ i j : Fin 8, i ≠ j → ¬ AreSimilar (candidate i) (candidate j) := by
  intro i j hij hsim
  have hchar : (candidate i).charpoly = (candidate j).charpoly := by
    obtain ⟨P, hP, hAP⟩ := hsim
    exact Matrix.charpoly_eq_of_mul_eq_mul hP hAP
  have hk : candK i = candK j := by
    have hr : (candidate i).charpoly.rootMultiplicity 0
        = (candidate j).charpoly.rootMultiplicity 0 := by rw [hchar]
    rwa [candidate_rootMultiplicity_zero i, candidate_rootMultiplicity_zero j] at hr
  fin_cases i <;> fin_cases j <;> simp_all [candK]
  all_goals
    first
    | (have h := rank_sub_one_eq_of_areSimilar hsim
       rw [rank_sub_one_zero, rank_sub_one_one] at h
       exact absurd h (by norm_num))
    | (have h := rank_eq_of_areSimilar hsim
       rw [rank_two, rank_four] at h
       exact absurd h (by norm_num))
    | (have h := rank_eq_of_areSimilar hsim
       rw [rank_three, rank_five] at h
       exact absurd h (by norm_num))
    | (have h := rank_eq_of_areSimilar hsim
       rw [rank_six, rank_seven] at h
       exact absurd h (by norm_num))


/-! ### Conjugation and basis-action helpers -/

private lemma conj_of_basis_action {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} [Fintype ι]
    (bf bg : Basis ι ℂ V) (f g : Module.End ℂ V) (C : Matrix ι ι ℂ)
    (hf : ∀ j, f (bf j) = ∑ i, C i j • bf i)
    (hg : ∀ j, g (bg j) = ∑ i, C i j • bg i) :
    (bf.equiv bg (Equiv.refl ι)).conj f = g := by
  classical
  apply bg.ext
  intro j
  rw [LinearEquiv.conj_apply_apply]
  have hsymm : (bf.equiv bg (Equiv.refl ι)).symm (bg j) = bf j := by
    rw [Basis.equiv_symm]
    simp
  have happly : ∀ i, (bf.equiv bg (Equiv.refl ι)) (bf i) = bg i := by
    intro i; simp
  rw [hsymm, hf j, map_sum]
  simp only [map_smul, happly]
  rw [hg j]

private lemma similar_of_conj_toLin'_five (A B : Matrix (Fin 5) (Fin 5) ℂ)
    (h : ∃ e : (Fin 5 → ℂ) ≃ₗ[ℂ] (Fin 5 → ℂ),
      e.conj (Matrix.toLin' A) = Matrix.toLin' B) :
    AreSimilar A B := by
  obtain ⟨e, he⟩ := h
  let hlin : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) := e.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' hlin, ?_, ?_⟩
  · have hunit : IsUnit (Matrix.toLin' (LinearMap.toMatrix' hlin)) := by
      rw [Matrix.toLin'_toMatrix']
      exact (Module.End.isUnit_iff _).mpr e.symm.bijective
    have hPunit : IsUnit (LinearMap.toMatrix' hlin) := Matrix.isUnit_toLin'_iff.mp hunit
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hPunit)
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    have hx : e ((Matrix.toLin' A) (e.symm x)) = (Matrix.toLin' B) x := by
      have := congrArg (fun T : Module.End ℂ (Fin 5 → ℂ) => T x) he
      simpa [LinearEquiv.conj_apply_apply] using this
    have := congrArg e.symm hx
    simpa [hlin, LinearEquiv.apply_symm_apply] using this

private lemma toLin'_basisFun_action (C : Matrix (Fin 5) (Fin 5) ℂ) (j : Fin 5) :
    (Matrix.toLin' C) (Pi.basisFun ℂ (Fin 5) j) = ∑ i, C i j • Pi.basisFun ℂ (Fin 5) i := by
  rw [Pi.basisFun_apply, Matrix.toLin'_apply]
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply, Finset.sum_apply]

/-! ### Endomorphism polynomial evaluation helpers -/

section EndPoly

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private lemma aeval_end_X_mul_X_sub_one_sq (f : Module.End ℂ V) :
    aeval f ((X : ℂ[X]) * (X - 1) ^ 2) = f * (f - 1) ^ 2 := by
  simp [map_mul, map_pow, map_sub, aeval_X]

private lemma aeval_end_X_sq_mul_X_sub_one (f : Module.End ℂ V) :
    aeval f ((X : ℂ[X]) ^ 2 * (X - 1)) = f ^ 2 * (f - 1) := by
  simp [map_mul, map_pow, map_sub, aeval_X]

private lemma aeval_end_X_mul_X_sub_one (f : Module.End ℂ V) :
    aeval f ((X : ℂ[X]) * (X - 1)) = f * (f - 1) := by
  simp [map_mul, map_sub, aeval_X]

private lemma aeval_end_X_sub_one_sq (f : Module.End ℂ V) :
    aeval f ((X - 1 : ℂ[X]) ^ 2) = (f - 1) ^ 2 := by
  simp [map_pow, map_sub, aeval_X]

private lemma aeval_end_X_sq (f : Module.End ℂ V) :
    aeval f ((X : ℂ[X]) ^ 2) = f ^ 2 := by
  simp [map_pow, aeval_X]

private lemma aeval_comm (f : Module.End ℂ V) (p : ℂ[X]) :
    aeval f p * f = f * aeval f p := by
  calc aeval f p * f = aeval f p * aeval f X := by rw [aeval_X]
    _ = aeval f (p * X) := (map_mul (aeval f) p X).symm
    _ = aeval f (X * p) := by rw [mul_comm p X]
    _ = aeval f X * aeval f p := map_mul (aeval f) X p
    _ = f * aeval f p := by rw [aeval_X]

private lemma mapsTo_ker_aeval (f : Module.End ℂ V) (p : ℂ[X]) :
    ∀ x ∈ LinearMap.ker (aeval f p), f x ∈ LinearMap.ker (aeval f p) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  calc aeval f p (f x) = (aeval f p * f) x := (mul_apply_eq_comp _ _ _).symm
    _ = (f * aeval f p) x := by rw [aeval_comm]
    _ = f (aeval f p x) := mul_apply_eq_comp _ _ _
    _ = 0 := by rw [hx, map_zero]

private lemma isCompl_ker_aeval_of_isCoprime (f : Module.End ℂ V) {p q : ℂ[X]}
    (hcop : IsCoprime p q) (h : aeval f (p * q) = 0) :
    IsCompl (LinearMap.ker (aeval f p)) (LinearMap.ker (aeval f q)) := by
  obtain ⟨u, v, huv⟩ := hcop
  have hsum : aeval f (u * p) + aeval f (v * q) = 1 := by
    rw [← map_add, huv, map_one]
  have hpvq : ∀ x : V, aeval f p (aeval f v (aeval f q x)) = 0 := by
    intro x
    have hzero : aeval f p * aeval f v * aeval f q = 0 := by
      rw [← map_mul, ← map_mul]
      have hpq : p * v * q = v * (p * q) := by ring
      rw [hpq, map_mul, h, mul_zero]
    have := congrArg (fun T : Module.End ℂ V => T x) hzero
    simpa [mul_apply_eq_comp, mul_assoc] using this
  have hqup : ∀ x : V, aeval f q (aeval f u (aeval f p x)) = 0 := by
    intro x
    have hzero : aeval f q * aeval f u * aeval f p = 0 := by
      rw [← map_mul, ← map_mul]
      have hpq : q * u * p = u * (p * q) := by ring
      rw [hpq, map_mul, h, mul_zero]
    have := congrArg (fun T : Module.End ℂ V => T x) hzero
    simpa [mul_apply_eq_comp, mul_assoc] using this
  have hdecomp : ∀ x : V, x = aeval f u (aeval f p x) + aeval f v (aeval f q x) := by
    intro x
    have := congrArg (fun T : Module.End ℂ V => T x) hsum
    simpa [map_mul, mul_apply_eq_comp, eq_comm] using this
  apply IsCompl.of_eq
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hx
    obtain ⟨hpx, hqx⟩ := hx
    have hx' := hdecomp x
    simpa [hpx, hqx] using hx'
  · rw [eq_top_iff]
    intro x _
    have hx := hdecomp x
    have h2 : aeval f v (aeval f q x) ∈ LinearMap.ker (aeval f p) := hpvq x
    have h1 : aeval f u (aeval f p x) ∈ LinearMap.ker (aeval f q) := hqup x
    rw [hx, add_comm]
    exact Submodule.add_mem_sup h2 h1

end EndPoly

/-! ### Combined basis evaluation -/

section CombinedBasis

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private lemma combined_apply_left
    (V0 V1 : Submodule ℂ V) (h : IsCompl V0 V1) {k m : ℕ} (hkm : k + m = 5)
    (b0 : Basis (Fin k) ℂ V0) (b1 : Basis (Fin m) ℂ V1)
    (j : Fin 5) (hj : (j : ℕ) < k) :
    (((b0.prod b1).map (Submodule.prodEquivOfIsCompl V0 V1 h)).reindex
      (finSumFinEquiv.trans (finCongr hkm))) j = (b0 ⟨j, hj⟩ : V) := by
  rw [Basis.reindex_apply, Basis.map_apply]
  have h1 : (finCongr hkm).symm j = Fin.castAdd m ⟨j, hj⟩ := by
    apply Fin.ext
    simp
  rw [show (finSumFinEquiv.trans (finCongr hkm)).symm j
      = finSumFinEquiv.symm ((finCongr hkm).symm j) from rfl, h1,
    finSumFinEquiv_symm_apply_castAdd, Basis.prod_apply]
  simp

private lemma combined_apply_right
    (V0 V1 : Submodule ℂ V) (h : IsCompl V0 V1) {k m : ℕ} (hkm : k + m = 5)
    (b0 : Basis (Fin k) ℂ V0) (b1 : Basis (Fin m) ℂ V1)
    (t : Fin m) :
    (((b0.prod b1).map (Submodule.prodEquivOfIsCompl V0 V1 h)).reindex
      (finSumFinEquiv.trans (finCongr hkm))) (finCongr hkm (Fin.natAdd k t)) = (b1 t : V) := by
  rw [Basis.reindex_apply, Basis.map_apply]
  have h1 : (finCongr hkm).symm (finCongr hkm (Fin.natAdd k t)) = Fin.natAdd k t := by
    simp
  rw [show (finSumFinEquiv.trans (finCongr hkm)).symm _
      = finSumFinEquiv.symm ((finCongr hkm).symm _) from rfl, h1,
    finSumFinEquiv_symm_apply_natAdd, Basis.prod_apply]
  simp

end CombinedBasis

/-! ### Square-zero operator classification -/

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

private lemma eq_smul_of_add_eq_zero {f w : W} {a b : ℂ} (h : a • f + b • w = 0) (hb : b ≠ 0) :
    w = (-a / b) • f := by
  have h1 : b • w = (-a) • f := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h
  calc w = b⁻¹ • (b • w) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
    _ = b⁻¹ • ((-a) • f) := by rw [h1]
    _ = (-a / b) • f := by rw [smul_smul]; congr 1; ring_nf

private lemma eq_smul_add_smul_of_add_add_eq_zero {x y z : W} {a b c : ℂ}
    (h : a • x + b • y + c • z = 0) (hc : c ≠ 0) :
    z = (-a / c) • x + (-b / c) • y := by
  have h' : (a • x + b • y) + c • z = 0 := by simpa [add_assoc] using h
  have h1 : c • z = -(a • x + b • y) := eq_neg_of_add_eq_zero_right h'
  have h2 : c • z = (-a) • x + (-b) • y := by
    rw [h1, neg_add, neg_smul, neg_smul]
  calc z = c⁻¹ • (c • z) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • ((-a) • x + (-b) • y) := by rw [h2]
    _ = c⁻¹ • ((-a) • x) + c⁻¹ • ((-b) • y) := by rw [smul_add]
    _ = (-a / c) • x + (-b / c) • y := by
        rw [smul_smul, smul_smul]; congr 1 <;> ring_nf

private lemma finrank_span_pair_of_notMem {f w : W} (hf : f ≠ 0)
    (hw : w ∉ Submodule.span ℂ {f}) : finrank ℂ (Submodule.span ℂ {f, w}) = 2 := by
  have hli : LinearIndependent ℂ ![f, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • f + g 1 • w = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply hw
      rw [Submodule.mem_span_singleton]
      have hw_eq : w = (-(g 0) / g 1) • f := by
        simpa using eq_smul_of_add_eq_zero hsum hne
      exact ⟨-(g 0) / g 1, hw_eq.symm⟩
    have hg0 : g 0 = 0 := by
      rcases (by simpa [hg1] using hsum) with h | h
      · exact h
      · exact absurd h hf
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hspan : Submodule.span ℂ (Set.range ![f, w]) = Submodule.span ℂ {f, w} := by
    simp [Set.pair_comm]
  rw [← hspan, finrank_span_eq_card hli]
  simp

private lemma range_le_ker_of_sq_zero (N : Module.End ℂ W) (hN2 : N ^ 2 = 0) :
    LinearMap.range N ≤ LinearMap.ker N := by
  rw [LinearMap.range_le_ker_iff, ← Module.End.mul_eq_comp]
  simpa [pow_two] using hN2

/-- 平方零、秩为 1、维数为 2 的算子有基 `[f, e]`，`N f = 0`, `N e = f`。 -/
private lemma sq_zero_dim2 (N : Module.End ℂ W) (hN2 : N ^ 2 = 0)
    (hd : finrank ℂ W = 2) (hr : finrank ℂ (LinearMap.range N) = 1) :
    ∃ b : Basis (Fin 2) ℂ W, N (b 0) = 0 ∧ N (b 1) = b 0 := by
  classical
  have hrange_le := range_le_ker_of_sq_zero N hN2
  let fB : Basis (Fin 1) ℂ (LinearMap.range N) :=
    Module.finBasisOfFinrankEq ℂ (LinearMap.range N) hr
  let f : W := ((fB 0 : LinearMap.range N) : W)
  have hf_mem : f ∈ LinearMap.range N := (fB 0).2
  have hf_ne : f ≠ 0 := by
    intro h
    have h0 : (fB 0 : LinearMap.range N) = 0 := Subtype.ext h
    exact fB.ne_zero 0 h0
  have hNf : N f = 0 := hrange_le hf_mem
  obtain ⟨e, he⟩ := LinearMap.mem_range.mp hf_mem
  have hli : LinearIndependent ℂ ![f, e] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • f + g 1 • e = 0 := by simpa [Fin.sum_univ_two] using hg
    have hNsum := congrArg N hsum
    simp [map_add, map_smul, hNf, he] at hNsum
    have hg1 : g 1 = 0 := by
      rcases hNsum with h | h
      · exact h
      · exact absurd h hf_ne
    have hg0 : g 0 = 0 := by
      rcases (by simpa [hg1] using hsum) with h | h
      · exact h
      · exact absurd h hf_ne
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  let b : Basis (Fin 2) ℂ W :=
    basisOfLinearIndependentOfCardEqFinrank (K := ℂ) (V := W) hli
      (by rw [Fintype.card_fin]; omega)
  have hb : ⇑b = ![f, e] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  refine ⟨b, ?_, ?_⟩
  · simp [hb, hNf]
  · simp [hb, he]

/-- 平方零、秩为 1、维数为 3 的算子有基 `[f, e, w]`，`N f = 0`, `N e = f`, `N w = 0`。 -/
private lemma sq_zero_dim3 (N : Module.End ℂ W) (hN2 : N ^ 2 = 0)
    (hd : finrank ℂ W = 3) (hr : finrank ℂ (LinearMap.range N) = 1) :
    ∃ b : Basis (Fin 3) ℂ W, N (b 0) = 0 ∧ N (b 1) = b 0 ∧ N (b 2) = 0 := by
  classical
  have hrange_le := range_le_ker_of_sq_zero N hN2
  let fB : Basis (Fin 1) ℂ (LinearMap.range N) :=
    Module.finBasisOfFinrankEq ℂ (LinearMap.range N) hr
  let f : W := ((fB 0 : LinearMap.range N) : W)
  have hf_mem : f ∈ LinearMap.range N := (fB 0).2
  have hf_ne : f ≠ 0 := by
    intro h
    have h0 : (fB 0 : LinearMap.range N) = 0 := Subtype.ext h
    exact fB.ne_zero 0 h0
  have hNf : N f = 0 := hrange_le hf_mem
  obtain ⟨e, he⟩ := LinearMap.mem_range.mp hf_mem
  have hker : finrank ℂ (LinearMap.ker N) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker N
    rw [hr, hd] at h
    omega
  have hnotle : ¬ (LinearMap.ker N ≤ Submodule.span ℂ {f}) := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    have h2 : finrank ℂ (Submodule.span ℂ {f}) = 1 := by
      simpa using finrank_span_singleton (K := ℂ) hf_ne
    rw [hker, h2] at h1
    omega
  obtain ⟨w, hwker, hwspan⟩ : ∃ w, w ∈ LinearMap.ker N ∧ w ∉ Submodule.span ℂ {f} := by
    by_contra h
    push Not at h
    exact hnotle (fun x hx => h x hx)
  have hNw : N w = 0 := by simpa [LinearMap.mem_ker] using hwker
  have hli : LinearIndependent ℂ ![f, e, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • f + g 1 • e + g 2 • w = 0 := by simpa [Fin.sum_univ_three] using hg
    have hNsum := congrArg N hsum
    simp [map_add, map_smul, hNf, hNw, he] at hNsum
    have hg1 : g 1 = 0 := by
      rcases hNsum with h | h
      · exact h
      · exact absurd h hf_ne
    have hsum2 : g 0 • f + g 2 • w = 0 := by simpa [hg1] using hsum
    have hg2 : g 2 = 0 := by
      by_contra hne
      apply hwspan
      rw [Submodule.mem_span_singleton]
      have hw_eq : w = (-(g 0) / g 2) • f := by
        simpa using eq_smul_of_add_eq_zero hsum2 hne
      exact ⟨-(g 0) / g 2, hw_eq.symm⟩
    have hg0 : g 0 = 0 := by
      rcases (by simpa [hg2] using hsum2) with h | h
      · exact h
      · exact absurd h hf_ne
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  let b : Basis (Fin 3) ℂ W :=
    basisOfLinearIndependentOfCardEqFinrank (K := ℂ) (V := W) hli
      (by rw [Fintype.card_fin]; omega)
  have hb : ⇑b = ![f, e, w] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  refine ⟨b, ?_, ?_, ?_⟩
  · simp [hb, hNf]
  · simp [hb, he]
  · simp [hb, hNw]

/-- 平方零、秩为 2、维数为 4 的算子有基 `[f₁, e₁, f₂, e₂]`，
`N f₁ = 0`, `N e₁ = f₁`, `N f₂ = 0`, `N e₂ = f₂`。 -/
private lemma sq_zero_dim4_rank2 (N : Module.End ℂ W) (hN2 : N ^ 2 = 0)
    (hd : finrank ℂ W = 4) (hr : finrank ℂ (LinearMap.range N) = 2) :
    ∃ b : Basis (Fin 4) ℂ W, N (b 0) = 0 ∧ N (b 1) = b 0 ∧ N (b 2) = 0 ∧ N (b 3) = b 2 := by
  classical
  have hrange_le := range_le_ker_of_sq_zero N hN2
  let fB : Basis (Fin 2) ℂ (LinearMap.range N) :=
    Module.finBasisOfFinrankEq ℂ (LinearMap.range N) hr
  let f : Fin 2 → W := fun i => ((fB i : LinearMap.range N) : W)
  have hf_mem : ∀ i, f i ∈ LinearMap.range N := fun i => (fB i).2
  have hf_li : LinearIndependent ℂ f := by
    have h := fB.linearIndependent.map' (LinearMap.range N).subtype (Submodule.ker_subtype _)
    exact h
  have hNf : ∀ i, N (f i) = 0 := fun i => hrange_le (hf_mem i)
  have hex : ∀ i, ∃ e : W, N e = f i := fun i => LinearMap.mem_range.mp (hf_mem i)
  choose e he using hex
  have hli : LinearIndependent ℂ ![f 0, e 0, f 1, e 1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • f 0 + g 1 • e 0 + g 2 • f 1 + g 3 • e 1 = 0 := by
      simpa [Fin.sum_univ_four] using hg
    have hNsum := congrArg N hsum
    simp [map_add, map_smul, hNf, he] at hNsum
    have hrel1 : ∑ i : Fin 2, (![g 1, g 3] : Fin 2 → ℂ) i • f i = 0 := by
      simpa [Fin.sum_univ_two] using hNsum
    have hc1 := (Fintype.linearIndependent_iff.mp hf_li) (![g 1, g 3] : Fin 2 → ℂ) hrel1
    have hg1 : g 1 = 0 := hc1 0
    have hg3 : g 3 = 0 := hc1 1
    have hrel2 : ∑ i : Fin 2, (![g 0, g 2] : Fin 2 → ℂ) i • f i = 0 := by
      have := hsum
      rw [hg1, hg3] at this
      simpa [Fin.sum_univ_two] using this
    have hc2 := (Fintype.linearIndependent_iff.mp hf_li) (![g 0, g 2] : Fin 2 → ℂ) hrel2
    have hg0 : g 0 = 0 := hc2 0
    have hg2 : g 2 = 0 := hc2 1
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
  let b : Basis (Fin 4) ℂ W :=
    basisOfLinearIndependentOfCardEqFinrank (K := ℂ) (V := W) hli
      (by rw [Fintype.card_fin]; omega)
  have hb : ⇑b = ![f 0, e 0, f 1, e 1] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · simp [hb, hNf]
  · simp [hb, he]
  · simp [hb, hNf]
  · simp [hb, he]

/-- 平方零、秩为 1、维数为 4 的算子有基 `[f, e, w₁, w₂]`，
`N f = 0`, `N e = f`, `N w₁ = 0`, `N w₂ = 0`。 -/
private lemma sq_zero_dim4_rank1 (N : Module.End ℂ W) (hN2 : N ^ 2 = 0)
    (hd : finrank ℂ W = 4) (hr : finrank ℂ (LinearMap.range N) = 1) :
    ∃ b : Basis (Fin 4) ℂ W, N (b 0) = 0 ∧ N (b 1) = b 0 ∧ N (b 2) = 0 ∧ N (b 3) = 0 := by
  classical
  have hrange_le := range_le_ker_of_sq_zero N hN2
  let fB : Basis (Fin 1) ℂ (LinearMap.range N) :=
    Module.finBasisOfFinrankEq ℂ (LinearMap.range N) hr
  let f : W := ((fB 0 : LinearMap.range N) : W)
  have hf_mem : f ∈ LinearMap.range N := (fB 0).2
  have hf_ne : f ≠ 0 := by
    intro h
    have h0 : (fB 0 : LinearMap.range N) = 0 := Subtype.ext h
    exact fB.ne_zero 0 h0
  have hNf : N f = 0 := hrange_le hf_mem
  obtain ⟨e, he⟩ := LinearMap.mem_range.mp hf_mem
  have hker : finrank ℂ (LinearMap.ker N) = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker N
    rw [hr, hd] at h
    omega
  have hnotle1 : ¬ (LinearMap.ker N ≤ Submodule.span ℂ {f}) := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    have h2 : finrank ℂ (Submodule.span ℂ {f}) = 1 := by
      simpa using finrank_span_singleton (K := ℂ) hf_ne
    rw [hker, h2] at h1
    omega
  obtain ⟨w1, hw1ker, hw1span⟩ : ∃ w, w ∈ LinearMap.ker N ∧ w ∉ Submodule.span ℂ {f} := by
    by_contra h
    push Not at h
    exact hnotle1 (fun x hx => h x hx)
  have hNw1 : N w1 = 0 := by simpa [LinearMap.mem_ker] using hw1ker
  have hspan2 : finrank ℂ (Submodule.span ℂ {f, w1}) = 2 :=
    finrank_span_pair_of_notMem hf_ne hw1span
  have hnotle2 : ¬ (LinearMap.ker N ≤ Submodule.span ℂ {f, w1}) := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    rw [hker, hspan2] at h1
    omega
  obtain ⟨w2, hw2ker, hw2span⟩ : ∃ w, w ∈ LinearMap.ker N ∧ w ∉ Submodule.span ℂ {f, w1} := by
    by_contra h
    push Not at h
    exact hnotle2 (fun x hx => h x hx)
  have hNw2 : N w2 = 0 := by simpa [LinearMap.mem_ker] using hw2ker
  have hli : LinearIndependent ℂ ![f, e, w1, w2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • f + g 1 • e + g 2 • w1 + g 3 • w2 = 0 := by
      simpa [Fin.sum_univ_four] using hg
    have hNsum := congrArg N hsum
    simp [map_add, map_smul, hNf, hNw1, hNw2, he] at hNsum
    have hg1 : g 1 = 0 := by
      rcases hNsum with h | h
      · exact h
      · exact absurd h hf_ne
    have hsum2 : g 0 • f + g 2 • w1 + g 3 • w2 = 0 := by simpa [hg1] using hsum
    have hg3 : g 3 = 0 := by
      by_contra hne
      apply hw2span
      rw [Submodule.mem_span_pair]
      have hw_eq : w2 = (-(g 0) / g 3) • f + (-(g 2) / g 3) • w1 := by
        simpa using eq_smul_add_smul_of_add_add_eq_zero hsum2 hne
      exact ⟨-(g 0) / g 3, -(g 2) / g 3, hw_eq.symm⟩
    have hg2 : g 2 = 0 := by
      by_contra hne
      apply hw1span
      rw [Submodule.mem_span_singleton]
      have hsum3 : g 0 • f + g 2 • w1 = 0 := by simpa [hg3] using hsum2
      have hw_eq : w1 = (-(g 0) / g 2) • f := by
        simpa using eq_smul_of_add_eq_zero hsum3 hne
      exact ⟨-(g 0) / g 2, hw_eq.symm⟩
    have hg0 : g 0 = 0 := by
      rcases (by simpa [hg1, hg2, hg3] using hsum) with h | h
      · exact h
      · exact absurd h hf_ne
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
  let b : Basis (Fin 4) ℂ W :=
    basisOfLinearIndependentOfCardEqFinrank (K := ℂ) (V := W) hli
      (by rw [Fintype.card_fin]; omega)
  have hb : ⇑b = ![f, e, w1, w2] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · simp [hb, hNf]
  · simp [hb, he]
  · simp [hb, hNw1]
  · simp [hb, hNw2]

/-! ### Minimal polynomial and dimension helpers -/

private lemma p43_natDegree_X_mul_X_sub_one : ((X : ℂ[X]) * (X - 1)).natDegree = 2 := by
  rw [show (X - 1 : ℂ[X]) = X - C 1 by simp,
    natDegree_mul X_ne_zero (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C]

private lemma p43_X_mul_X_sub_one_dvd_of_isRoot_zero_one {m : ℂ[X]} (h0 : m.IsRoot 0)
    (h1 : m.IsRoot 1) : X * (X - 1) ∣ m := by
  have hX : X ∣ m := by
    have h := (Polynomial.dvd_iff_isRoot (p := m) (a := 0)).mpr h0
    simpa using h
  obtain ⟨q, rfl⟩ := hX
  have hq1 : q.IsRoot 1 := by
    have := h1
    rw [Polynomial.IsRoot, eval_mul, eval_X] at this
    simpa using this
  obtain ⟨r, rfl⟩ := (Polynomial.dvd_iff_isRoot (p := q) (a := 1)).mpr hq1
  refine ⟨r, ?_⟩
  rw [show (X - C 1 : ℂ[X]) = X - 1 by simp]
  ring

private lemma minpoly_eq_of_degree_three_roots {m : ℂ[X]} (hmon : m.Monic)
    (hdeg : m.natDegree = 3) (h0 : m.IsRoot 0) (h1 : m.IsRoot 1)
    (hroots : ∀ x, m.IsRoot x → x = 0 ∨ x = 1) :
    m = X * (X - 1) ^ 2 ∨ m = X ^ 2 * (X - 1) := by
  have hX : (X : ℂ[X]) ≠ 0 := X_ne_zero
  have hX1 : (X - 1 : ℂ[X]) ≠ 0 := by simpa using (X_sub_C_ne_zero (1 : ℂ))
  obtain ⟨q, rfl⟩ := p43_X_mul_X_sub_one_dvd_of_isRoot_zero_one h0 h1
  have hq0 : q ≠ 0 := by
    intro hq
    rw [hq, mul_zero] at hdeg
    simp at hdeg
  have hdegq : q.natDegree = 1 := by
    have h := hdeg
    rw [natDegree_mul (mul_ne_zero hX hX1) hq0, p43_natDegree_X_mul_X_sub_one] at h
    omega
  have hXmon : ((X : ℂ[X]) * (X - 1)).Monic := by
    have h : (X - 1 : ℂ[X]) = X - C 1 := by simp
    rw [h]
    exact monic_X.mul (monic_X_sub_C 1)
  have hqmon : q.Monic := hXmon.of_mul_monic_left hmon
  have hq : q = X + C (q.coeff 0) := hqmon.eq_X_add_C hdegq
  obtain ⟨c, hc⟩ := exists_root_of_natDegree_eq_one (p := q) hdegq
  have hcroot : (X * (X - 1) * q).IsRoot c := by
    rw [Polynomial.IsRoot, eval_mul, eval_mul]
    rw [Polynomial.IsRoot] at hc
    rw [hc]
    ring
  have hr := hroots c hcroot
  have hcoeff : q.coeff 0 = -c := by
    have hce : q.eval c = 0 := hc
    rw [hq, eval_add, eval_X, eval_C] at hce
    linear_combination hce
  have hqc : q = X - C c := by
    rw [hq, hcoeff, map_neg]
    ring
  rcases hr with hc0 | hc1
  · right
    rw [hqc, hc0]
    simp
    ring
  · left
    rw [hqc, hc1]
    simp
    ring

private lemma two_le_finrank_of_sq_zero_ne_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (N : Module.End ℂ W) (hN2 : N ^ 2 = 0) (hN : N ≠ 0) :
    2 ≤ finrank ℂ W := by
  have hle : LinearMap.range N ≤ LinearMap.ker N := range_le_ker_of_sq_zero N hN2
  have hrange_ne : LinearMap.range N ≠ ⊥ := by
    rw [Ne, LinearMap.range_eq_bot]
    exact hN
  have hpos : 1 ≤ finrank ℂ (LinearMap.range N) := by rwa [Submodule.one_le_finrank_iff]
  have hmono : finrank ℂ (LinearMap.range N) ≤ finrank ℂ (LinearMap.ker N) :=
    Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker N
  omega

private lemma one_le_finrank_ker_of_charpoly_root_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (f : Module.End ℂ W) (h : f.charpoly.IsRoot 0) :
    1 ≤ finrank ℂ (LinearMap.ker f) := by
  have heig : f.HasEigenvalue 0 := (Module.End.hasEigenvalue_iff_isRoot_charpoly f 0).mpr h
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero] at heig
  rwa [Submodule.one_le_finrank_iff]

private lemma one_le_finrank_ker_sub_one_of_charpoly_root_one {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (f : Module.End ℂ W) (h : f.charpoly.IsRoot 1) :
    1 ≤ finrank ℂ (LinearMap.ker (f - 1)) := by
  have heig : f.HasEigenvalue 1 := (Module.End.hasEigenvalue_iff_isRoot_charpoly f 1).mpr h
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] at heig
  have heq : f - (1 : ℂ) • (1 : Module.End ℂ W) = f - 1 := by simp
  rw [heq] at heig
  rwa [Submodule.one_le_finrank_iff]

private lemma combined_apply_right' {V : Type*} [AddCommGroup V] [Module ℂ V]
    (V0 V1 : Submodule ℂ V) (h : IsCompl V0 V1) {k m : ℕ} (hkm : k + m = 5)
    (b0 : Basis (Fin k) ℂ V0) (b1 : Basis (Fin m) ℂ V1)
    (j : Fin 5) (t : Fin m) (hj : (j : ℕ) = k + (t : ℕ)) :
    (((b0.prod b1).map (Submodule.prodEquivOfIsCompl V0 V1 h)).reindex
      (finSumFinEquiv.trans (finCongr hkm))) j = (b1 t : V) := by
  rw [← combined_apply_right V0 V1 h hkm b0 b1 t]
  congr 1
  apply Fin.ext
  simp [hj]

private lemma similar_of_basis_action (A C : Matrix (Fin 5) (Fin 5) ℂ)
    (B : Basis (Fin 5) ℂ (Fin 5 → ℂ))
    (hact : ∀ j, (Matrix.toLin' A) (B j) = ∑ i, C i j • B i) :
    AreSimilar A C := by
  have hconj := conj_of_basis_action B (Pi.basisFun ℂ (Fin 5)) (Matrix.toLin' A)
    (Matrix.toLin' C) C hact (toLin'_basisFun_action C)
  exact similar_of_conj_toLin'_five A C ⟨_, hconj⟩

theorem p4_3 : ∀ A : Matrix (Fin 5) (Fin 5) ℂ, Admissible A → ∃ i : Fin 8, AreSimilar A (candidate i) := by
  intro A hA
  let f : Module.End ℂ (Fin 5 → ℂ) := Matrix.toLin' A
  have hchar : f.charpoly = A.charpoly := Matrix.charpoly_toLin' A
  have hmin : minpoly ℂ f = minpoly ℂ A := Matrix.minpoly_toLin' A
  have hfchar0 : f.charpoly.IsRoot 0 := by rw [hchar]; exact hA.1
  have hfchar1 : f.charpoly.IsRoot 1 := by rw [hchar]; exact hA.2.1
  have hfchar_roots : ∀ x, f.charpoly.IsRoot x → x = 0 ∨ x = 1 := by
    intro x hx
    rw [hchar] at hx
    exact hA.2.2.1 x hx
  have hfmin_deg : (minpoly ℂ f).natDegree = 3 := by rw [hmin]; exact hA.2.2.2
  have hmin0 : (minpoly ℂ f).IsRoot 0 := by
    rw [← Module.End.hasEigenvalue_iff_isRoot]
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact hfchar0
  have hmin1 : (minpoly ℂ f).IsRoot 1 := by
    rw [← Module.End.hasEigenvalue_iff_isRoot]
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact hfchar1
  have hmin_roots : ∀ x, (minpoly ℂ f).IsRoot x → x = 0 ∨ x = 1 := by
    intro x hx
    have heig : f.HasEigenvalue x := (Module.End.hasEigenvalue_iff_isRoot).mpr hx
    exact hfchar_roots x ((Module.End.hasEigenvalue_iff_isRoot_charpoly f x).mp heig)
  have hform : minpoly ℂ f = X * (X - 1) ^ 2 ∨ minpoly ℂ f = X ^ 2 * (X - 1) :=
    minpoly_eq_of_degree_three_roots (minpoly.monic (Algebra.IsIntegral.isIntegral f))
      hfmin_deg hmin0 hmin1 hmin_roots
  have hnot : aeval f ((X : ℂ[X]) * (X - 1)) ≠ 0 := by
    intro hzero
    have hdvd : minpoly ℂ f ∣ X * (X - 1) := minpoly.dvd ℂ f hzero
    have hpne : ((X : ℂ[X]) * (X - 1)) ≠ 0 :=
      mul_ne_zero X_ne_zero (by simpa using (X_sub_C_ne_zero (1 : ℂ)))
    have hle := Polynomial.natDegree_le_of_dvd hdvd hpne
    rw [hfmin_deg, p43_natDegree_X_mul_X_sub_one] at hle
    omega
  rcases hform with hformI | hformII
  · -- Case I: minpoly = X * (X - 1)^2
    let V0 : Submodule ℂ (Fin 5 → ℂ) := LinearMap.ker f
    let V1 : Submodule ℂ (Fin 5 → ℂ) := LinearMap.ker ((f - 1) ^ 2)
    have hV0inv : ∀ x ∈ V0, f x ∈ V0 := by
      intro x hx
      have hx' : f x = 0 := by simpa [V0] using hx
      change f (f x) = 0
      rw [hx', map_zero]
    have hV1inv : ∀ x ∈ V1, f x ∈ V1 := by
      intro x hx
      have hx' : x ∈ LinearMap.ker (aeval f ((X - 1 : ℂ[X]) ^ 2)) := by
        rw [aeval_end_X_sub_one_sq]; exact hx
      have hfx := mapsTo_ker_aeval f ((X - 1 : ℂ[X]) ^ 2) x hx'
      rw [aeval_end_X_sub_one_sq] at hfx
      exact hfx
    have hzero : aeval f ((X : ℂ[X]) * (X - 1) ^ 2) = 0 := by
      rw [← hformI]; exact minpoly.aeval ℂ f
    have hcop : IsCoprime (X : ℂ[X]) ((X - 1) ^ 2) := ⟨2 - X, 1, by ring⟩
    have hcompl : IsCompl V0 V1 := by
      have h := isCompl_ker_aeval_of_isCoprime f hcop hzero
      simpa [V0, V1, aeval_end_X_sub_one_sq] using h
    have hkm_sum : finrank ℂ V0 + finrank ℂ V1 = 5 := by
      have h := Submodule.finrank_add_eq_of_isCompl hcompl
      rwa [Module.finrank_fin_fun ℂ] at h
    have hk1 : 1 ≤ finrank ℂ V0 := by
      have := one_le_finrank_ker_of_charpoly_root_zero f hfchar0
      simpa [V0] using this
    have hm1 : 1 ≤ finrank ℂ V1 := by
      have hker_le : LinearMap.ker (f - 1) ≤ V1 := by
        intro x hx
        change (f - 1) ((f - 1) x) = 0
        have hx' : (f - 1) x = 0 := hx
        rw [hx', map_zero]
      have h1 := one_le_finrank_ker_sub_one_of_charpoly_root_one f hfchar1
      have h2 := Submodule.finrank_mono hker_le
      omega
    have hV1inv' : ∀ x ∈ V1, (f - 1) x ∈ V1 := fun x hx => V1.sub_mem (hV1inv x hx) hx
    let N : Module.End ℂ V1 := (f - 1).restrict hV1inv'
    have hN2 : N ^ 2 = 0 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      have hx : ((f - 1 : Module.End ℂ (Fin 5 → ℂ)) ^ 2) (x : Fin 5 → ℂ) = 0 := x.2
      rw [pow_two, mul_apply_eq_comp] at hx
      calc ((N (N x) : V1) : Fin 5 → ℂ)
          = (f - 1) ((N x : V1) : Fin 5 → ℂ) := by simp [N]
        _ = (f - 1) ((f - 1) (x : Fin 5 → ℂ)) := by simp [N]
        _ = 0 := hx
    have hN_ne : N ≠ 0 := by
      intro hN0
      apply hnot
      rw [aeval_end_X_mul_X_sub_one]
      apply LinearMap.ext
      intro x
      have hx : x ∈ V0 ⊔ V1 := by
        rw [hcompl.sup_eq_top]
        exact Submodule.mem_top
      rw [Submodule.mem_sup] at hx
      obtain ⟨x0, hx0, x1, hx1, rfl⟩ := hx
      have hfx0 : f x0 = 0 := by simpa [V0] using hx0
      have hfx1 : f x1 = x1 := by
        have hNx : ((N ⟨x1, hx1⟩ : V1) : Fin 5 → ℂ) = 0 := by
          rw [hN0]; simp
        have hco : ((N ⟨x1, hx1⟩ : V1) : Fin 5 → ℂ) = (f - 1) x1 := by simp [N]
        have hfe : (f - 1) x1 = 0 := by rw [← hco, hNx]
        have h := congrArg (fun y : Fin 5 → ℂ => y + x1) hfe
        simpa using h
      rw [mul_apply_eq_comp]
      have h0' : (f - 1) x0 = -x0 := by
        rw [LinearMap.sub_apply, one_apply_eq_self, hfx0]; simp
      have h1' : (f - 1) x1 = 0 := by
        rw [LinearMap.sub_apply, one_apply_eq_self, hfx1]; simp
      rw [show (f - 1) (x0 + x1) = (f - 1) x0 + (f - 1) x1 from map_add _ _ _]
      rw [h0', h1']
      simp [hfx0]
    have hr1 : 1 ≤ finrank ℂ (LinearMap.range N) := by
      rw [Submodule.one_le_finrank_iff]
      exact fun h => hN_ne ((LinearMap.range_eq_bot).mp h)
    have hr2 : 2 * finrank ℂ (LinearMap.range N) ≤ finrank ℂ V1 := by
      have hle : LinearMap.range N ≤ LinearMap.ker N := range_le_ker_of_sq_zero N hN2
      have hmono := Submodule.finrank_mono hle
      have hrn := LinearMap.finrank_range_add_finrank_ker N
      omega
    have hk_cases : finrank ℂ V0 = 1 ∨ finrank ℂ V0 = 2 ∨ finrank ℂ V0 = 3 := by
      have h2 := two_le_finrank_of_sq_zero_ne_zero N hN2 hN_ne
      omega
    rcases hk_cases with hk | hk | hk
    · -- k = 1
      have hm4 : finrank ℂ V1 = 4 := by omega
      have hr_cases : finrank ℂ (LinearMap.range N) = 1 ∨ finrank ℂ (LinearMap.range N) = 2 := by
        omega
      rcases hr_cases with hr | hr
      · -- candidate 1: k=1, r=1
        let b0 : Basis (Fin 1) ℂ V0 := Module.finBasisOfFinrankEq ℂ V0 hk
        obtain ⟨b1, hb10, hb11, hb12, hb13⟩ := sq_zero_dim4_rank1 N hN2 hm4 hr
        have hkm14 : (1 : ℕ) + 4 = 5 := by norm_num
        let B : Basis (Fin 5) ℂ (Fin 5 → ℂ) :=
          ((b0.prod b1).map (Submodule.prodEquivOfIsCompl V0 V1 hcompl)).reindex
            (finSumFinEquiv.trans (finCongr hkm14))
        have hB0 : B 0 = (b0 ⟨0, by norm_num⟩ : Fin 5 → ℂ) := by
          simpa [B] using combined_apply_left V0 V1 hcompl hkm14 b0 b1 (0 : Fin 5) (by norm_num)
        have hB1 : B 1 = (b1 0 : Fin 5 → ℂ) :=
          combined_apply_right' V0 V1 hcompl hkm14 b0 b1 (1 : Fin 5) (0 : Fin 4) (by norm_num)
        have hB2 : B 2 = (b1 1 : Fin 5 → ℂ) :=
          combined_apply_right' V0 V1 hcompl hkm14 b0 b1 (2 : Fin 5) (1 : Fin 4) (by norm_num)
        have hB3 : B 3 = (b1 2 : Fin 5 → ℂ) :=
          combined_apply_right' V0 V1 hcompl hkm14 b0 b1 (3 : Fin 5) (2 : Fin 4) (by norm_num)
        have hB4 : B 4 = (b1 3 : Fin 5 → ℂ) :=
          combined_apply_right' V0 V1 hcompl hkm14 b0 b1 (4 : Fin 5) (3 : Fin 4) (by norm_num)
        have hf_eq : ∀ y : V1, f (y : Fin 5 → ℂ) = ((N y : V1) : Fin 5 → ℂ) + (y : Fin 5 → ℂ) := by
          intro y
          have hco : ((N y : V1) : Fin 5 → ℂ) = (f - 1) (y : Fin 5 → ℂ) := by simp [N]
          rw [hco]
          simp
        have hfv0 : f ((b0 ⟨0, by norm_num⟩ : V0) : Fin 5 → ℂ) = 0 := by simp [V0]
        have hfv1 : f ((b1 0 : V1) : Fin 5 → ℂ) = ((b1 0 : V1) : Fin 5 → ℂ) := by
          rw [hf_eq (b1 0), hb10]; simp
        have hfv2 : f ((b1 1 : V1) : Fin 5 → ℂ) = ((b1 0 : V1) : Fin 5 → ℂ) + ((b1 1 : V1) : Fin 5 → ℂ) := by
          rw [hf_eq (b1 1), hb11]
        have hfv3 : f ((b1 2 : V1) : Fin 5 → ℂ) = ((b1 2 : V1) : Fin 5 → ℂ) := by
          rw [hf_eq (b1 2), hb12]; simp
        have hfv4 : f ((b1 3 : V1) : Fin 5 → ℂ) = ((b1 3 : V1) : Fin 5 → ℂ) := by
          rw [hf_eq (b1 3), hb13]; simp
        have hact : ∀ j, (Matrix.toLin' A) (B j) = ∑ i, (candidate 1) i j • B i := by
          intro j
          change f (B j) = _
          fin_cases j <;>
            simp [Fin.sum_univ_five, hB0, hB1, hB2, hB3, hB4, hfv0, hfv1, hfv2, hfv3, hfv4,
              candidate]
        exact ⟨1, similar_of_basis_action A (candidate 1) B hact⟩
      · -- candidate 0: k=1, r=2
        let b0 : Basis (Fin 1) ℂ V0 := Module.finBasisOfFinrankEq ℂ V0 hk
        obtain ⟨b1, hb10, hb11, hb12, hb13⟩ := sq_zero_dim4_rank2 N hN2 hm4 hr
        have hkm14 : (1 : ℕ) + 4 = 5 := by norm_num
        let B : Basis (Fin 5) ℂ (Fin 5 → ℂ) :=
          ((b0.prod b1).map (Submodule.prodEquivOfIsCompl V0 V1 hcompl)).reindex
            (finSumFinEquiv.trans (finCongr hkm14))
        have hB0 : B 0 = (b0 ⟨0, by norm_num⟩ : Fin 5 → ℂ) := by
          simpa [B] using combined_apply_left V0 V1 hcompl hkm14 b0 b1 (0 : Fin 5) (by norm_num)
        have hB1 : B 1 = (b1 0 : Fin 5 → ℂ) :=
          combined_apply_right' V0 V1 hcompl hkm14 b0 b1 (1 : Fin 5) (0 : Fin 4) (by norm_num)
        have hB2 : B 2 = (b1 1 : Fin 5 → ℂ) :=
          combined_apply_right' V0 V1 hcompl hkm14 b0 b1 (2 : Fin 5) (1 : Fin 4) (by norm_num)
        have hB3 : B 3 = (b1 2 : Fin 5 → ℂ) :=
          combined_apply_right' V0 V1 hcompl hkm14 b0 b1 (3 : Fin 5) (2 : Fin 4) (by norm_num)
        have hB4 : B 4 = (b1 3 : Fin 5 → ℂ) :=
          combined_apply_right' V0 V1 hcompl hkm14 b0 b1 (4 : Fin 5) (3 : Fin 4) (by norm_num)
        have hf_eq : ∀ y : V1, f (y : Fin 5 → ℂ) = ((N y : V1) : Fin 5 → ℂ) + (y : Fin 5 → ℂ) := by
          intro y
          have hco : ((N y : V1) : Fin 5 → ℂ) = (f - 1) (y : Fin 5 → ℂ) := by simp [N]
          rw [hco]
          simp
        have hfv0 : f ((b0 ⟨0, by norm_num⟩ : V0) : Fin 5 → ℂ) = 0 := by simp [V0]
        have hfv1 : f ((b1 0 : V1) : Fin 5 → ℂ) = ((b1 0 : V1) : Fin 5 → ℂ) := by
          rw [hf_eq (b1 0), hb10]; simp
        have hfv2 : f ((b1 1 : V1) : Fin 5 → ℂ) = ((b1 0 : V1) : Fin 5 → ℂ) + ((b1 1 : V1) : Fin 5 → ℂ) := by
          rw [hf_eq (b1 1), hb11]
        have hfv3 : f ((b1 2 : V1) : Fin 5 → ℂ) = ((b1 2 : V1) : Fin 5 → ℂ) := by
          rw [hf_eq (b1 2), hb12]; simp
        have hfv4 : f ((b1 3 : V1) : Fin 5 → ℂ) = ((b1 2 : V1) : Fin 5 → ℂ) + ((b1 3 : V1) : Fin 5 → ℂ) := by
          rw [hf_eq (b1 3), hb13]
        have hact : ∀ j, (Matrix.toLin' A) (B j) = ∑ i, (candidate 0) i j • B i := by
          intro j
          change f (B j) = _
          fin_cases j <;>
            simp [Fin.sum_univ_five, hB0, hB1, hB2, hB3, hB4, hfv0, hfv1, hfv2, hfv3, hfv4,
              candidate]
        exact ⟨0, similar_of_basis_action A (candidate 0) B hact⟩
    · -- k = 2
      have hm3 : finrank ℂ V1 = 3 := by omega
      have hr : finrank ℂ (LinearMap.range N) = 1 := by omega
      let b0 : Basis (Fin 2) ℂ V0 := Module.finBasisOfFinrankEq ℂ V0 hk
      obtain ⟨b1, hb10, hb11, hb12⟩ := sq_zero_dim3 N hN2 hm3 hr
      have hkm23 : (2 : ℕ) + 3 = 5 := by norm_num
      let B : Basis (Fin 5) ℂ (Fin 5 → ℂ) :=
        ((b0.prod b1).map (Submodule.prodEquivOfIsCompl V0 V1 hcompl)).reindex
          (finSumFinEquiv.trans (finCongr hkm23))
      have hB0 : B 0 = (b0 ⟨0, by norm_num⟩ : Fin 5 → ℂ) := by
        simpa [B] using combined_apply_left V0 V1 hcompl hkm23 b0 b1 (0 : Fin 5) (by norm_num)
      have hB1 : B 1 = (b0 ⟨1, by norm_num⟩ : Fin 5 → ℂ) := by
        simpa [B] using combined_apply_left V0 V1 hcompl hkm23 b0 b1 (1 : Fin 5) (by norm_num)
      have hB2 : B 2 = (b1 0 : Fin 5 → ℂ) :=
        combined_apply_right' V0 V1 hcompl hkm23 b0 b1 (2 : Fin 5) (0 : Fin 3) (by norm_num)
      have hB3 : B 3 = (b1 1 : Fin 5 → ℂ) :=
        combined_apply_right' V0 V1 hcompl hkm23 b0 b1 (3 : Fin 5) (1 : Fin 3) (by norm_num)
      have hB4 : B 4 = (b1 2 : Fin 5 → ℂ) :=
        combined_apply_right' V0 V1 hcompl hkm23 b0 b1 (4 : Fin 5) (2 : Fin 3) (by norm_num)
      have hf_eq : ∀ y : V1, f (y : Fin 5 → ℂ) = ((N y : V1) : Fin 5 → ℂ) + (y : Fin 5 → ℂ) := by
        intro y
        have hco : ((N y : V1) : Fin 5 → ℂ) = (f - 1) (y : Fin 5 → ℂ) := by simp [N]
        rw [hco]
        simp
      have hfv0 : f ((b0 ⟨0, by norm_num⟩ : V0) : Fin 5 → ℂ) = 0 := by simp [V0]
      have hfv1 : f ((b0 ⟨1, by norm_num⟩ : V0) : Fin 5 → ℂ) = 0 := by simp [V0]
      have hfv2 : f ((b1 0 : V1) : Fin 5 → ℂ) = ((b1 0 : V1) : Fin 5 → ℂ) := by
        rw [hf_eq (b1 0), hb10]; simp
      have hfv3 : f ((b1 1 : V1) : Fin 5 → ℂ) = ((b1 0 : V1) : Fin 5 → ℂ) + ((b1 1 : V1) : Fin 5 → ℂ) := by
        rw [hf_eq (b1 1), hb11]
      have hfv4 : f ((b1 2 : V1) : Fin 5 → ℂ) = ((b1 2 : V1) : Fin 5 → ℂ) := by
        rw [hf_eq (b1 2), hb12]; simp
      have hact : ∀ j, (Matrix.toLin' A) (B j) = ∑ i, (candidate 2) i j • B i := by
        intro j
        change f (B j) = _
        fin_cases j <;>
          simp [Fin.sum_univ_five, hB0, hB1, hB2, hB3, hB4, hfv0, hfv1, hfv2, hfv3, hfv4,
            candidate]
      exact ⟨2, similar_of_basis_action A (candidate 2) B hact⟩
    · -- k = 3
      have hm2 : finrank ℂ V1 = 2 := by omega
      have hr : finrank ℂ (LinearMap.range N) = 1 := by omega
      let b0 : Basis (Fin 3) ℂ V0 := Module.finBasisOfFinrankEq ℂ V0 hk
      obtain ⟨b1, hb10, hb11⟩ := sq_zero_dim2 N hN2 hm2 hr
      have hkm32 : (3 : ℕ) + 2 = 5 := by norm_num
      let B : Basis (Fin 5) ℂ (Fin 5 → ℂ) :=
        ((b0.prod b1).map (Submodule.prodEquivOfIsCompl V0 V1 hcompl)).reindex
          (finSumFinEquiv.trans (finCongr hkm32))
      have hB0 : B 0 = (b0 ⟨0, by norm_num⟩ : Fin 5 → ℂ) := by
        simpa [B] using combined_apply_left V0 V1 hcompl hkm32 b0 b1 (0 : Fin 5) (by norm_num)
      have hB1 : B 1 = (b0 ⟨1, by norm_num⟩ : Fin 5 → ℂ) := by
        simpa [B] using combined_apply_left V0 V1 hcompl hkm32 b0 b1 (1 : Fin 5) (by norm_num)
      have hB2 : B 2 = (b0 ⟨2, by norm_num⟩ : Fin 5 → ℂ) := by
        simpa [B] using combined_apply_left V0 V1 hcompl hkm32 b0 b1 (2 : Fin 5) (by norm_num)
      have hB3 : B 3 = (b1 0 : Fin 5 → ℂ) :=
        combined_apply_right' V0 V1 hcompl hkm32 b0 b1 (3 : Fin 5) (0 : Fin 2) (by norm_num)
      have hB4 : B 4 = (b1 1 : Fin 5 → ℂ) :=
        combined_apply_right' V0 V1 hcompl hkm32 b0 b1 (4 : Fin 5) (1 : Fin 2) (by norm_num)
      have hf_eq : ∀ y : V1, f (y : Fin 5 → ℂ) = ((N y : V1) : Fin 5 → ℂ) + (y : Fin 5 → ℂ) := by
        intro y
        have hco : ((N y : V1) : Fin 5 → ℂ) = (f - 1) (y : Fin 5 → ℂ) := by simp [N]
        rw [hco]
        simp
      have hfv0 : f ((b0 ⟨0, by norm_num⟩ : V0) : Fin 5 → ℂ) = 0 := by simp [V0]
      have hfv1 : f ((b0 ⟨1, by norm_num⟩ : V0) : Fin 5 → ℂ) = 0 := by simp [V0]
      have hfv2 : f ((b0 ⟨2, by norm_num⟩ : V0) : Fin 5 → ℂ) = 0 := by simp [V0]
      have hfv3 : f ((b1 0 : V1) : Fin 5 → ℂ) = ((b1 0 : V1) : Fin 5 → ℂ) := by
        rw [hf_eq (b1 0), hb10]; simp
      have hfv4 : f ((b1 1 : V1) : Fin 5 → ℂ) = ((b1 0 : V1) : Fin 5 → ℂ) + ((b1 1 : V1) : Fin 5 → ℂ) := by
        rw [hf_eq (b1 1), hb11]
      have hact : ∀ j, (Matrix.toLin' A) (B j) = ∑ i, (candidate 3) i j • B i := by
        intro j
        change f (B j) = _
        fin_cases j <;>
          simp [Fin.sum_univ_five, hB0, hB1, hB2, hB3, hB4, hfv0, hfv1, hfv2, hfv3, hfv4,
            candidate]
      exact ⟨3, similar_of_basis_action A (candidate 3) B hact⟩
  · -- Case II: minpoly = X^2 * (X - 1)
    let V0 : Submodule ℂ (Fin 5 → ℂ) := LinearMap.ker (f ^ 2)
    let V1 : Submodule ℂ (Fin 5 → ℂ) := LinearMap.ker (f - 1)
    have hV0inv : ∀ x ∈ V0, f x ∈ V0 := by
      intro x hx
      have hx' : x ∈ LinearMap.ker (aeval f ((X : ℂ[X]) ^ 2)) := by
        rw [aeval_end_X_sq]; exact hx
      have hfx := mapsTo_ker_aeval f ((X : ℂ[X]) ^ 2) x hx'
      rw [aeval_end_X_sq] at hfx
      exact hfx
    have hV1inv : ∀ x ∈ V1, f x ∈ V1 := by
      intro x hx
      have hx' : (f - 1) x = 0 := by simpa [V1] using hx
      have hfx : f x = x := by
        have h := congrArg (fun y : Fin 5 → ℂ => y + x) hx'
        simpa using h
      change (f - 1) (f x) = 0
      rw [hfx, hx']
    have hfV1 : ∀ y : V1, f (y : Fin 5 → ℂ) = (y : Fin 5 → ℂ) := by
      intro y
      have hy : (f - 1) (y : Fin 5 → ℂ) = 0 := by simpa [V1] using y.2
      have h := congrArg (fun z : Fin 5 → ℂ => z + (y : Fin 5 → ℂ)) hy
      rw [zero_add] at h
      rw [LinearMap.sub_apply, one_apply_eq_self, sub_add_cancel] at h
      exact h
    have hzero : aeval f ((X : ℂ[X]) ^ 2 * (X - 1)) = 0 := by
      rw [← hformII]; exact minpoly.aeval ℂ f
    have hcop : IsCoprime ((X : ℂ[X]) ^ 2) (X - 1) := ⟨1, -(X + 1), by ring⟩
    have hcompl : IsCompl V0 V1 := by
      have h := isCompl_ker_aeval_of_isCoprime f hcop hzero
      simpa [V0, V1, aeval_end_X_sq] using h
    have hkm_sum : finrank ℂ V0 + finrank ℂ V1 = 5 := by
      have h := Submodule.finrank_add_eq_of_isCompl hcompl
      rwa [Module.finrank_fin_fun ℂ] at h
    have hm1 : 1 ≤ finrank ℂ V1 := by
      have := one_le_finrank_ker_sub_one_of_charpoly_root_one f hfchar1
      simpa [V1] using this
    let N : Module.End ℂ V0 := f.restrict hV0inv
    have hN2 : N ^ 2 = 0 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      have hx : (f ^ 2) (x : Fin 5 → ℂ) = 0 := by simpa [V0] using x.2
      rw [pow_two, mul_apply_eq_comp] at hx
      calc ((N (N x) : V0) : Fin 5 → ℂ) = f ((N x : V0) : Fin 5 → ℂ) := by simp [N]
        _ = f (f (x : Fin 5 → ℂ)) := by simp [N]
        _ = 0 := hx
    have hN_ne : N ≠ 0 := by
      intro hN0
      apply hnot
      rw [aeval_end_X_mul_X_sub_one]
      apply LinearMap.ext
      intro x
      have hx : x ∈ V0 ⊔ V1 := by
        rw [hcompl.sup_eq_top]
        exact Submodule.mem_top
      rw [Submodule.mem_sup] at hx
      obtain ⟨x0, hx0, x1, hx1, rfl⟩ := hx
      have hfx0 : f x0 = 0 := by
        have hNx : ((N ⟨x0, hx0⟩ : V0) : Fin 5 → ℂ) = 0 := by rw [hN0]; simp
        have hco : ((N ⟨x0, hx0⟩ : V0) : Fin 5 → ℂ) = f x0 := by simp [N]
        rw [← hco, hNx]
      have hfx1 : f x1 = x1 := hfV1 ⟨x1, hx1⟩
      rw [mul_apply_eq_comp]
      have h0' : (f - 1) x0 = -x0 := by rw [LinearMap.sub_apply, one_apply_eq_self, hfx0]; simp
      have h1' : (f - 1) x1 = 0 := by rw [LinearMap.sub_apply, one_apply_eq_self, hfx1]; simp
      rw [show (f - 1) (x0 + x1) = (f - 1) x0 + (f - 1) x1 from map_add _ _ _]
      rw [h0', h1']
      simp [hfx0]
    have hk2 : 2 ≤ finrank ℂ V0 := two_le_finrank_of_sq_zero_ne_zero N hN2 hN_ne
    have hr1 : 1 ≤ finrank ℂ (LinearMap.range N) := by
      rw [Submodule.one_le_finrank_iff]
      exact fun h => hN_ne ((LinearMap.range_eq_bot).mp h)
    have hr2 : 2 * finrank ℂ (LinearMap.range N) ≤ finrank ℂ V0 := by
      have hle : LinearMap.range N ≤ LinearMap.ker N := range_le_ker_of_sq_zero N hN2
      have hmono := Submodule.finrank_mono hle
      have hrn := LinearMap.finrank_range_add_finrank_ker N
      omega
    have hk_cases : finrank ℂ V0 = 2 ∨ finrank ℂ V0 = 3 ∨ finrank ℂ V0 = 4 := by omega
    rcases hk_cases with hk | hk | hk
    · -- k=2, candidate 4
      have hm3 : finrank ℂ V1 = 3 := by omega
      have hr : finrank ℂ (LinearMap.range N) = 1 := by omega
      obtain ⟨b0, hb00, hb01⟩ := sq_zero_dim2 N hN2 hk hr
      have hb00' : N (b0 (0 : Fin 2)) = 0 := by simpa using hb00
      have hb01' : N (b0 (1 : Fin 2)) = b0 (0 : Fin 2) := by simpa using hb01
      let b1 : Basis (Fin 3) ℂ V1 := Module.finBasisOfFinrankEq ℂ V1 hm3
      have hkm23 : (2 : ℕ) + 3 = 5 := by norm_num
      let B : Basis (Fin 5) ℂ (Fin 5 → ℂ) :=
        ((b0.prod b1).map (Submodule.prodEquivOfIsCompl V0 V1 hcompl)).reindex
          (finSumFinEquiv.trans (finCongr hkm23))
      have hB0 : B 0 = (b0 (0 : Fin 2) : Fin 5 → ℂ) := by
        simpa [B] using combined_apply_left V0 V1 hcompl hkm23 b0 b1 (0 : Fin 5) (by norm_num)
      have hB1 : B 1 = (b0 (1 : Fin 2) : Fin 5 → ℂ) := by
        simpa [B] using combined_apply_left V0 V1 hcompl hkm23 b0 b1 (1 : Fin 5) (by norm_num)
      have hB2 : B 2 = (b1 0 : Fin 5 → ℂ) :=
        combined_apply_right' V0 V1 hcompl hkm23 b0 b1 (2 : Fin 5) (0 : Fin 3) (by norm_num)
      have hB3 : B 3 = (b1 1 : Fin 5 → ℂ) :=
        combined_apply_right' V0 V1 hcompl hkm23 b0 b1 (3 : Fin 5) (1 : Fin 3) (by norm_num)
      have hB4 : B 4 = (b1 2 : Fin 5 → ℂ) :=
        combined_apply_right' V0 V1 hcompl hkm23 b0 b1 (4 : Fin 5) (2 : Fin 3) (by norm_num)
      have hf_eq : ∀ y : V0, f (y : Fin 5 → ℂ) = ((N y : V0) : Fin 5 → ℂ) := by
        intro y; simp [N]
      have hfv0 : f ((b0 (0 : Fin 2) : V0) : Fin 5 → ℂ) = 0 := by
        rw [hf_eq (b0 (0 : Fin 2)), hb00']; simp
      have hfv1 : f ((b0 (1 : Fin 2) : V0) : Fin 5 → ℂ) =
          ((b0 (0 : Fin 2) : V0) : Fin 5 → ℂ) := by
        rw [hf_eq (b0 (1 : Fin 2)), hb01']
      have hfv2 : f ((b1 0 : V1) : Fin 5 → ℂ) = ((b1 0 : V1) : Fin 5 → ℂ) := hfV1 (b1 0)
      have hfv3 : f ((b1 1 : V1) : Fin 5 → ℂ) = ((b1 1 : V1) : Fin 5 → ℂ) := hfV1 (b1 1)
      have hfv4 : f ((b1 2 : V1) : Fin 5 → ℂ) = ((b1 2 : V1) : Fin 5 → ℂ) := hfV1 (b1 2)
      have hact : ∀ j, (Matrix.toLin' A) (B j) = ∑ i, (candidate 4) i j • B i := by
        intro j
        change f (B j) = _
        fin_cases j <;>
          simp [Fin.sum_univ_five, hB0, hB1, hB2, hB3, hB4, hfv0, hfv1, hfv2, hfv3, hfv4,
            candidate]
      exact ⟨4, similar_of_basis_action A (candidate 4) B hact⟩
    · -- k=3, candidate 5
      have hm2 : finrank ℂ V1 = 2 := by omega
      have hr : finrank ℂ (LinearMap.range N) = 1 := by omega
      obtain ⟨b0, hb00, hb01, hb02⟩ := sq_zero_dim3 N hN2 hk hr
      have hb00' : N (b0 (0 : Fin 3)) = 0 := by simpa using hb00
      have hb01' : N (b0 (1 : Fin 3)) = b0 (0 : Fin 3) := by simpa using hb01
      have hb02' : N (b0 (2 : Fin 3)) = 0 := by simpa using hb02
      let b1 : Basis (Fin 2) ℂ V1 := Module.finBasisOfFinrankEq ℂ V1 hm2
      have hkm32 : (3 : ℕ) + 2 = 5 := by norm_num
      let B : Basis (Fin 5) ℂ (Fin 5 → ℂ) :=
        ((b0.prod b1).map (Submodule.prodEquivOfIsCompl V0 V1 hcompl)).reindex
          (finSumFinEquiv.trans (finCongr hkm32))
      have hB0 : B 0 = (b0 (0 : Fin 3) : Fin 5 → ℂ) := by
        simpa [B] using combined_apply_left V0 V1 hcompl hkm32 b0 b1 (0 : Fin 5) (by norm_num)
      have hB1 : B 1 = (b0 (1 : Fin 3) : Fin 5 → ℂ) := by
        simpa [B] using combined_apply_left V0 V1 hcompl hkm32 b0 b1 (1 : Fin 5) (by norm_num)
      have hB2 : B 2 = (b0 (2 : Fin 3) : Fin 5 → ℂ) := by
        simpa [B] using combined_apply_left V0 V1 hcompl hkm32 b0 b1 (2 : Fin 5) (by norm_num)
      have hB3 : B 3 = (b1 0 : Fin 5 → ℂ) :=
        combined_apply_right' V0 V1 hcompl hkm32 b0 b1 (3 : Fin 5) (0 : Fin 2) (by norm_num)
      have hB4 : B 4 = (b1 1 : Fin 5 → ℂ) :=
        combined_apply_right' V0 V1 hcompl hkm32 b0 b1 (4 : Fin 5) (1 : Fin 2) (by norm_num)
      have hf_eq : ∀ y : V0, f (y : Fin 5 → ℂ) = ((N y : V0) : Fin 5 → ℂ) := by
        intro y; simp [N]
      have hfv0 : f ((b0 (0 : Fin 3) : V0) : Fin 5 → ℂ) = 0 := by
        rw [hf_eq (b0 (0 : Fin 3)), hb00']; simp
      have hfv1 : f ((b0 (1 : Fin 3) : V0) : Fin 5 → ℂ) =
          ((b0 (0 : Fin 3) : V0) : Fin 5 → ℂ) := by
        rw [hf_eq (b0 (1 : Fin 3)), hb01']
      have hfv2 : f ((b0 (2 : Fin 3) : V0) : Fin 5 → ℂ) = 0 := by
        rw [hf_eq (b0 (2 : Fin 3)), hb02']; simp
      have hfv3 : f ((b1 0 : V1) : Fin 5 → ℂ) = ((b1 0 : V1) : Fin 5 → ℂ) := hfV1 (b1 0)
      have hfv4 : f ((b1 1 : V1) : Fin 5 → ℂ) = ((b1 1 : V1) : Fin 5 → ℂ) := hfV1 (b1 1)
      have hact : ∀ j, (Matrix.toLin' A) (B j) = ∑ i, (candidate 5) i j • B i := by
        intro j
        change f (B j) = _
        fin_cases j <;>
          simp [Fin.sum_univ_five, hB0, hB1, hB2, hB3, hB4, hfv0, hfv1, hfv2, hfv3, hfv4,
            candidate]
      exact ⟨5, similar_of_basis_action A (candidate 5) B hact⟩
    · -- k=4
      have hm1eq : finrank ℂ V1 = 1 := by omega
      have hr_cases : finrank ℂ (LinearMap.range N) = 1 ∨ finrank ℂ (LinearMap.range N) = 2 := by
        omega
      rcases hr_cases with hr | hr
      · -- candidate 7: k=4, r=1
        obtain ⟨b0, hb00, hb01, hb02, hb03⟩ := sq_zero_dim4_rank1 N hN2 hk hr
        have hb00' : N (b0 (0 : Fin 4)) = 0 := by simpa using hb00
        have hb01' : N (b0 (1 : Fin 4)) = b0 (0 : Fin 4) := by simpa using hb01
        have hb02' : N (b0 (2 : Fin 4)) = 0 := by simpa using hb02
        have hb03' : N (b0 (3 : Fin 4)) = 0 := by simpa using hb03
        let b1 : Basis (Fin 1) ℂ V1 := Module.finBasisOfFinrankEq ℂ V1 hm1eq
        have hkm41 : (4 : ℕ) + 1 = 5 := by norm_num
        let B : Basis (Fin 5) ℂ (Fin 5 → ℂ) :=
          ((b0.prod b1).map (Submodule.prodEquivOfIsCompl V0 V1 hcompl)).reindex
            (finSumFinEquiv.trans (finCongr hkm41))
        have hB0 : B 0 = (b0 (0 : Fin 4) : Fin 5 → ℂ) := by
          simpa [B] using combined_apply_left V0 V1 hcompl hkm41 b0 b1 (0 : Fin 5) (by norm_num)
        have hB1 : B 1 = (b0 (1 : Fin 4) : Fin 5 → ℂ) := by
          simpa [B] using combined_apply_left V0 V1 hcompl hkm41 b0 b1 (1 : Fin 5) (by norm_num)
        have hB2 : B 2 = (b0 (2 : Fin 4) : Fin 5 → ℂ) := by
          simpa [B] using combined_apply_left V0 V1 hcompl hkm41 b0 b1 (2 : Fin 5) (by norm_num)
        have hB3 : B 3 = (b0 (3 : Fin 4) : Fin 5 → ℂ) := by
          simpa [B] using combined_apply_left V0 V1 hcompl hkm41 b0 b1 (3 : Fin 5) (by norm_num)
        have hB4 : B 4 = (b1 0 : Fin 5 → ℂ) :=
          combined_apply_right' V0 V1 hcompl hkm41 b0 b1 (4 : Fin 5) (0 : Fin 1) (by norm_num)
        have hf_eq : ∀ y : V0, f (y : Fin 5 → ℂ) = ((N y : V0) : Fin 5 → ℂ) := by
          intro y; simp [N]
        have hfv0 : f ((b0 (0 : Fin 4) : V0) : Fin 5 → ℂ) = 0 := by
          rw [hf_eq (b0 (0 : Fin 4)), hb00']; simp
        have hfv1 : f ((b0 (1 : Fin 4) : V0) : Fin 5 → ℂ) =
            ((b0 (0 : Fin 4) : V0) : Fin 5 → ℂ) := by
          rw [hf_eq (b0 (1 : Fin 4)), hb01']
        have hfv2 : f ((b0 (2 : Fin 4) : V0) : Fin 5 → ℂ) = 0 := by
          rw [hf_eq (b0 (2 : Fin 4)), hb02']; simp
        have hfv3 : f ((b0 (3 : Fin 4) : V0) : Fin 5 → ℂ) = 0 := by
          rw [hf_eq (b0 (3 : Fin 4)), hb03']; simp
        have hfv4 : f ((b1 0 : V1) : Fin 5 → ℂ) = ((b1 0 : V1) : Fin 5 → ℂ) := hfV1 (b1 0)
        have hact : ∀ j, (Matrix.toLin' A) (B j) = ∑ i, (candidate 7) i j • B i := by
          intro j
          change f (B j) = _
          fin_cases j <;>
            simp [Fin.sum_univ_five, hB0, hB1, hB2, hB3, hB4, hfv0, hfv1, hfv2, hfv3, hfv4,
              candidate]
        exact ⟨7, similar_of_basis_action A (candidate 7) B hact⟩
      · -- candidate 6: k=4, r=2
        obtain ⟨b0, hb00, hb01, hb02, hb03⟩ := sq_zero_dim4_rank2 N hN2 hk hr
        have hb00' : N (b0 (0 : Fin 4)) = 0 := by simpa using hb00
        have hb01' : N (b0 (1 : Fin 4)) = b0 (0 : Fin 4) := by simpa using hb01
        have hb02' : N (b0 (2 : Fin 4)) = 0 := by simpa using hb02
        have hb03' : N (b0 (3 : Fin 4)) = b0 (2 : Fin 4) := by simpa using hb03
        let b1 : Basis (Fin 1) ℂ V1 := Module.finBasisOfFinrankEq ℂ V1 hm1eq
        have hkm41 : (4 : ℕ) + 1 = 5 := by norm_num
        let B : Basis (Fin 5) ℂ (Fin 5 → ℂ) :=
          ((b0.prod b1).map (Submodule.prodEquivOfIsCompl V0 V1 hcompl)).reindex
            (finSumFinEquiv.trans (finCongr hkm41))
        have hB0 : B 0 = (b0 (0 : Fin 4) : Fin 5 → ℂ) := by
          simpa [B] using combined_apply_left V0 V1 hcompl hkm41 b0 b1 (0 : Fin 5) (by norm_num)
        have hB1 : B 1 = (b0 (1 : Fin 4) : Fin 5 → ℂ) := by
          simpa [B] using combined_apply_left V0 V1 hcompl hkm41 b0 b1 (1 : Fin 5) (by norm_num)
        have hB2 : B 2 = (b0 (2 : Fin 4) : Fin 5 → ℂ) := by
          simpa [B] using combined_apply_left V0 V1 hcompl hkm41 b0 b1 (2 : Fin 5) (by norm_num)
        have hB3 : B 3 = (b0 (3 : Fin 4) : Fin 5 → ℂ) := by
          simpa [B] using combined_apply_left V0 V1 hcompl hkm41 b0 b1 (3 : Fin 5) (by norm_num)
        have hB4 : B 4 = (b1 0 : Fin 5 → ℂ) :=
          combined_apply_right' V0 V1 hcompl hkm41 b0 b1 (4 : Fin 5) (0 : Fin 1) (by norm_num)
        have hf_eq : ∀ y : V0, f (y : Fin 5 → ℂ) = ((N y : V0) : Fin 5 → ℂ) := by
          intro y; simp [N]
        have hfv0 : f ((b0 (0 : Fin 4) : V0) : Fin 5 → ℂ) = 0 := by
          rw [hf_eq (b0 (0 : Fin 4)), hb00']; simp
        have hfv1 : f ((b0 (1 : Fin 4) : V0) : Fin 5 → ℂ) =
            ((b0 (0 : Fin 4) : V0) : Fin 5 → ℂ) := by
          rw [hf_eq (b0 (1 : Fin 4)), hb01']
        have hfv2 : f ((b0 (2 : Fin 4) : V0) : Fin 5 → ℂ) = 0 := by
          rw [hf_eq (b0 (2 : Fin 4)), hb02']; simp
        have hfv3 : f ((b0 (3 : Fin 4) : V0) : Fin 5 → ℂ) =
            ((b0 (2 : Fin 4) : V0) : Fin 5 → ℂ) := by
          rw [hf_eq (b0 (3 : Fin 4)), hb03']
        have hfv4 : f ((b1 0 : V1) : Fin 5 → ℂ) = ((b1 0 : V1) : Fin 5 → ℂ) := hfV1 (b1 0)
        have hact : ∀ j, (Matrix.toLin' A) (B j) = ∑ i, (candidate 6) i j • B i := by
          intro j
          change f (B j) = _
          fin_cases j <;>
            simp [Fin.sum_univ_five, hB0, hB1, hB2, hB3, hB4, hfv0, hfv1, hfv2, hfv3, hfv4,
              candidate]
        exact ⟨6, similar_of_basis_action A (candidate 6) B hact⟩

theorem p4 : p4_stmt := ⟨p4_1, p4_2, p4_3⟩

end

end awesome_exams.ma111.midterm.y2020_spring.p4
