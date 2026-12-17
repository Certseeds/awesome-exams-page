module

public import awesome_exams.ma111.midterm.y2022_spring.p1_b.statement
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

open Polynomial Matrix

namespace awesome_exams.ma111.midterm.y2022_spring.p1_b

public section

variable {K : Type*} [Field K]

private lemma natDegree_minpoly_le_of_pow_eq_zero (A : Matrix (Fin 3) (Fin 3) K) {k : ℕ}
    (hk : A ^ k = 0) : (minpoly K A).natDegree ≤ k := by
  have hdvd : minpoly K A ∣ (X : K[X]) ^ k := by
    apply minpoly.dvd K A
    rw [map_pow, aeval_X, hk]
  have hXk : (X : K[X]) ^ k ≠ 0 := pow_ne_zero k (Polynomial.X_ne_zero)
  calc (minpoly K A).natDegree ≤ ((X : K[X]) ^ k).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hXk
    _ = k := Polynomial.natDegree_X_pow k

private lemma minpoly_eq_X_pow_of_pow_eq_zero (A : Matrix (Fin 3) (Fin 3) K) {k : ℕ}
    (hk : A ^ k = 0) : minpoly K A = X ^ (minpoly K A).natDegree := by
  set m : K[X] := minpoly K A with hm_def
  have hdvd : m ∣ (X : K[X]) ^ k := by
    apply minpoly.dvd K A
    rw [map_pow, aeval_X, hk]
  obtain ⟨q, hq⟩ := hdvd
  have hm_monic : m.Monic := minpoly.monic (Matrix.isIntegral A)
  have hXk_ne : (X : K[X]) ^ k ≠ 0 := pow_ne_zero k (Polynomial.X_ne_zero)
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hXk_ne
    rw [hq, hq0, mul_zero]
  have htd : ((X : K[X]) ^ k).natTrailingDegree = m.natTrailingDegree + q.natTrailingDegree := by
    rw [hq, Polynomial.natTrailingDegree_mul hm_monic.ne_zero hq_ne]
  have hnd : ((X : K[X]) ^ k).natDegree = m.natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul hm_monic.ne_zero hq_ne]
  rw [Polynomial.natTrailingDegree_X_pow] at htd
  rw [Polynomial.natDegree_X_pow] at hnd
  have hle := Polynomial.natTrailingDegree_le_natDegree m
  have hle' := Polynomial.natTrailingDegree_le_natDegree q
  have h1 : m.natTrailingDegree + q.natTrailingDegree = m.natDegree + q.natDegree := by
    rw [← htd, ← hnd]
  have heq : m.natTrailingDegree = m.natDegree := by
    omega
  exact hm_monic.eq_X_pow_iff_natTrailingDegree_eq_natDegree.mpr heq

private lemma pow_natDegree_minpoly_eq_zero (A : Matrix (Fin 3) (Fin 3) K) {k : ℕ}
    (hk : A ^ k = 0) : A ^ (minpoly K A).natDegree = 0 := by
  have hmeq := minpoly_eq_X_pow_of_pow_eq_zero A hk
  have h := minpoly.aeval K A
  rw [hmeq] at h
  simpa using h

private lemma natDegree_minpoly_pos (A : Matrix (Fin 3) (Fin 3) K) :
    0 < (minpoly K A).natDegree :=
  minpoly.natDegree_pos (Matrix.isIntegral A)

private lemma natDegree_minpoly_le_three (A : Matrix (Fin 3) (Fin 3) K) :
    (minpoly K A).natDegree ≤ 3 := by
  have hdvd : minpoly K A ∣ A.charpoly := Matrix.minpoly_dvd_charpoly A
  have hchar_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hle := Polynomial.natDegree_le_of_dvd hdvd hchar_ne
  have hdeg : A.charpoly.natDegree = 3 := by
    rw [Matrix.charpoly_natDegree_eq_dim]
    simp
  rw [hdeg] at hle
  exact hle


private def matCols (q : Fin 3 → (Fin 3 → K)) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => q j i

private def J2 : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
private def J3 : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 0, 0, 1; 0, 0, 0]

omit [Field K] in
private lemma matCols_col (q : Fin 3 → (Fin 3 → K)) : (matCols q).col = q := rfl

private lemma col_mul (A B : Matrix (Fin 3) (Fin 3) K) (j : Fin 3) :
    (A * B).col j = A.mulVec (B.col j) := by
  ext i
  simp [Matrix.col, Matrix.mulVec, Matrix.mul_apply, dotProduct]

private lemma matCols_mulVec_e0 (q : Fin 3 → (Fin 3 → K)) :
    (matCols q).mulVec ![1, 0, 0] = q 0 := by
  ext i
  simp [matCols, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matCols_mulVec_e1 (q : Fin 3 → (Fin 3 → K)) :
    (matCols q).mulVec ![0, 1, 0] = q 1 := by
  ext i
  simp [matCols, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matCols_mulVec_e2 (q : Fin 3 → (Fin 3 → K)) :
    (matCols q).mulVec ![0, 0, 1] = q 2 := by
  ext i
  simp [matCols, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma mul_matCols_eq {A : Matrix (Fin 3) (Fin 3) K} {q q' : Fin 3 → (Fin 3 → K)}
    (h : ∀ j, A.mulVec (q j) = q' j) : A * matCols q = matCols q' := by
  apply Matrix.col_injective
  funext j
  simpa [col_mul, matCols_col] using h j

private lemma matCols_mul_eq {J : Matrix (Fin 3) (Fin 3) K} {q q' : Fin 3 → (Fin 3 → K)}
    (h : ∀ j, (matCols q).mulVec (J.col j) = q' j) : matCols q * J = matCols q' := by
  apply Matrix.col_injective
  funext j
  simpa [col_mul, matCols_col] using h j

private lemma det_ne_zero_of_linearIndependent (q : Fin 3 → (Fin 3 → K))
    (h : LinearIndependent K q) : (matCols q).det ≠ 0 := by
  have hli : LinearIndependent K (matCols q).col := by rw [matCols_col]; exact h
  have hinj : Function.Injective (matCols q).mulVec := Matrix.mulVec_injective_iff.mpr hli
  have hunit : IsUnit (matCols q) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hdet : IsUnit (matCols q).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact isUnit_iff_ne_zero.mp hdet

private lemma exists_mulVec_ne_zero {A : Matrix (Fin 3) (Fin 3) K} (hA : A ≠ 0) :
    ∃ v : Fin 3 → K, A.mulVec v ≠ 0 := by
  by_contra h
  have h' : ∀ v, A.mulVec v = 0 := by
    intro v
    by_contra hv
    exact h ⟨v, hv⟩
  apply hA
  ext i j
  have hcol : A.col j = 0 := by
    have := h' (Pi.single j 1)
    rwa [Matrix.mulVec_single_one] at this
  have := congrFun hcol i
  simpa [Matrix.col] using this

private lemma J2_col_0 : (J2 : Matrix (Fin 3) (Fin 3) K).col 0 = 0 := by
  ext i; fin_cases i <;> simp [J2, Matrix.col]

private lemma J2_col_1 : (J2 : Matrix (Fin 3) (Fin 3) K).col 1 = ![1, 0, 0] := by
  ext i; fin_cases i <;> simp [J2, Matrix.col]

private lemma J2_col_2 : (J2 : Matrix (Fin 3) (Fin 3) K).col 2 = 0 := by
  ext i; fin_cases i <;> simp [J2, Matrix.col]

private lemma J3_col_0 : (J3 : Matrix (Fin 3) (Fin 3) K).col 0 = 0 := by
  ext i; fin_cases i <;> simp [J3, Matrix.col]

private lemma J3_col_1 : (J3 : Matrix (Fin 3) (Fin 3) K).col 1 = ![1, 0, 0] := by
  ext i; fin_cases i <;> simp [J3, Matrix.col]

private lemma J3_col_2 : (J3 : Matrix (Fin 3) (Fin 3) K).col 2 = ![0, 1, 0] := by
  ext i; fin_cases i <;> simp [J3, Matrix.col]


private lemma areSimilar_J2_of_natDegree (A : Matrix (Fin 3) (Fin 3) K)
    (hA : IsNilpotentMatrix A) (hr : (minpoly K A).natDegree = 2) :
    AreSimilar A J2 := by
  obtain ⟨k, hkpos, hk⟩ := hA
  have hAr : A ^ (minpoly K A).natDegree = 0 := pow_natDegree_minpoly_eq_zero A hk
  have hA2 : A ^ 2 = 0 := by rwa [hr] at hAr
  have hAne : A ≠ 0 := by
    intro hA0
    have hle := natDegree_minpoly_le_of_pow_eq_zero A (k := 1) (by rw [pow_one, hA0])
    rw [hr] at hle
    omega
  obtain ⟨v, hv⟩ := exists_mulVec_ne_zero hAne
  set u : Fin 3 → K := A.mulVec v with hu_def
  have hu_ne : u ≠ 0 := by simpa [hu_def] using hv
  have hAv : A.mulVec v = u := hu_def.symm
  have hAu : A.mulVec u = 0 := by
    rw [hu_def, Matrix.mulVec_mulVec, ← pow_two, hA2]
    simp
  have hpair : LinearIndependent K ![u, v] := by
    rw [LinearIndependent.pair_iff' hu_ne]
    intro a ha
    have h := congrArg (fun x => A.mulVec x) ha
    rw [hAv, Matrix.mulVec_smul, hAu, smul_zero] at h
    exact hu_ne h.symm
  have hfin : (2 : ℕ) < Module.finrank K (Fin 3 → K) := by
    rw [Module.finrank_fin_fun]
    norm_num
  obtain ⟨w0, hw0⟩ := exists_linearIndependent_snoc_of_lt_finrank hpair hfin
  let q : Fin 3 → (Fin 3 → K) := ![u, v, w0]
  have hq_snoc : q = Fin.snoc ![u, v] w0 := by
    funext i; fin_cases i <;> simp [q]
  have hliq : LinearIndependent K q := by
    rw [hq_snoc]; exact hw0
  have hw0_notmem : w0 ∉ Submodule.span K (Set.range ![u, v]) :=
    (linearIndependent_finSnoc.mp hw0).2
  have hspan : Submodule.span K (Set.range q) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank hliq (by simp)
  have hxmem : A.mulVec w0 ∈ Submodule.span K (Set.range q) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hxmem
  have hg_exp : g 0 • u + g 1 • v + g 2 • w0 = A.mulVec w0 := by
    rw [← hg]
    simp [Fin.sum_univ_three, q]
  have hA_w0 : A.mulVec (A.mulVec w0) = 0 := by
    rw [Matrix.mulVec_mulVec, ← pow_two, hA2]
    simp
  have hzero : g 1 • u + g 2 • (A.mulVec w0) = 0 := by
    have h := congrArg (fun x => A.mulVec x) hg_exp
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hAu, hAv, hA_w0, smul_zero,
      zero_add] at h
    simpa using h
  have hcomb : (g 1 + g 2 * g 0) • u + (g 2 * g 1) • v + (g 2 * g 2) • w0 = 0 := by
    rw [← hg_exp] at hzero
    simpa [smul_add, smul_smul, add_smul, add_assoc, add_comm, add_left_comm] using hzero
  have hsum : ∑ i, (![g 1 + g 2 * g 0, g 2 * g 1, g 2 * g 2] : Fin 3 → K) i • q i = 0 := by
    simpa [Fin.sum_univ_three, q, add_assoc] using hcomb
  have hcoef := (Fintype.linearIndependent_iff.mp hliq) _ hsum
  have hg2 : g 2 = 0 := by
    have h : g 2 * g 2 = 0 := by simpa using hcoef 2
    exact mul_self_eq_zero.mp h
  have hg1 : g 1 = 0 := by
    have h : g 1 + g 2 * g 0 = 0 := by simpa using hcoef 0
    simpa [hg2] using h
  have hxw : A.mulVec w0 = g 0 • u := by
    rw [← hg_exp, hg1, hg2]
    simp
  set w : Fin 3 → K := w0 - g 0 • v with hw_def
  have hAw : A.mulVec w = 0 := by
    rw [hw_def, Matrix.mulVec_sub, Matrix.mulVec_smul, hxw, hAv, sub_self]
  have hspan_uv : v ∈ Submodule.span K (Set.range ![u, v]) := by
    apply Submodule.subset_span
    exact ⟨1, by simp⟩
  have hw_notmem : w ∉ Submodule.span K (Set.range ![u, v]) := by
    intro hwmem
    apply hw0_notmem
    have h1 : w + g 0 • v ∈ Submodule.span K (Set.range ![u, v]) :=
      Submodule.add_mem _ hwmem (Submodule.smul_mem _ _ hspan_uv)
    have h2 : w + g 0 • v = w0 := by rw [hw_def]; simp
    rwa [h2] at h1
  let p : Fin 3 → (Fin 3 → K) := ![u, v, w]
  have hp_snoc : p = Fin.snoc ![u, v] w := by
    funext i; fin_cases i <;> simp [p]
  have hlip : LinearIndependent K p := by
    rw [hp_snoc]
    exact LinearIndependent.finSnoc hpair hw_notmem
  refine ⟨matCols p, det_ne_zero_of_linearIndependent p hlip, ?_⟩
  have hAP : A * matCols p = matCols ![0, u, 0] := by
    apply mul_matCols_eq
    intro j
    fin_cases j <;> simp [p, hAu, hAv, hAw]
  have hPJ2 : matCols p * J2 = matCols ![0, u, 0] := by
    apply matCols_mul_eq
    intro j
    fin_cases j
    · simp [J2_col_0]
    · change (matCols p).mulVec (J2.col 1) = ![0, u, 0] 1
      rw [J2_col_1, matCols_mulVec_e0]
      simp [p]
    · simp [J2_col_2]
  rw [hAP, hPJ2]


private lemma areSimilar_J3_of_natDegree (A : Matrix (Fin 3) (Fin 3) K)
    (hA : IsNilpotentMatrix A) (hr : (minpoly K A).natDegree = 3) :
    AreSimilar A J3 := by
  obtain ⟨k, hkpos, hk⟩ := hA
  have hAr : A ^ (minpoly K A).natDegree = 0 := pow_natDegree_minpoly_eq_zero A hk
  have hA3 : A ^ 3 = 0 := by rwa [hr] at hAr
  have hA2 : A ^ 2 ≠ 0 := by
    intro hA2
    have hle := natDegree_minpoly_le_of_pow_eq_zero A (k := 2) hA2
    rw [hr] at hle
    omega
  obtain ⟨v, hv⟩ := exists_mulVec_ne_zero (A := A ^ 2) hA2
  have hv' : A.mulVec (A.mulVec v) ≠ 0 := by
    rw [pow_two, ← Matrix.mulVec_mulVec] at hv
    exact hv
  set t : Fin 3 → K := A.mulVec v with ht_def
  set u : Fin 3 → K := A.mulVec t with hu_def
  have hAv : A.mulVec v = t := ht_def.symm
  have hAt : A.mulVec t = u := hu_def.symm
  have hu_ne : u ≠ 0 := hv'
  have hAu : A.mulVec u = 0 := by
    rw [hu_def, ht_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_two, ← pow_succ, hA3]
    simp
  have hli : LinearIndependent K ![u, t, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • u + g 1 • t + g 2 • v = 0 := by
      simpa [Fin.sum_univ_three] using hg
    have h2 : g 2 • u = 0 := by
      have h := congrArg (fun x => A.mulVec (A.mulVec x)) hg'
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hAu, hAt, hAv,
        Matrix.mulVec_zero, smul_zero, zero_add] at h
      simpa using h
    have hg2 : g 2 = 0 := (smul_eq_zero.mp h2).resolve_right hu_ne
    have h1 : g 1 • u = 0 := by
      have h := congrArg (fun x => A.mulVec x) hg'
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hAu, hAt, hAv,
        Matrix.mulVec_zero, smul_zero, zero_add] at h
      simpa [hg2, smul_zero, zero_add] using h
    have hg1 : g 1 = 0 := (smul_eq_zero.mp h1).resolve_right hu_ne
    have h0 : g 0 • u = 0 := by
      simpa [hg1, hg2] using hg'
    have hg0 : g 0 = 0 := (smul_eq_zero.mp h0).resolve_right hu_ne
    intro i
    fin_cases i <;> simp [hg0, hg1, hg2]
  let p : Fin 3 → (Fin 3 → K) := ![u, t, v]
  have hlip : LinearIndependent K p := by simpa [p] using hli
  refine ⟨matCols p, det_ne_zero_of_linearIndependent p hlip, ?_⟩
  have hAP : A * matCols p = matCols ![0, u, t] := by
    apply mul_matCols_eq
    intro j
    fin_cases j <;> simp [p, hAu, hAt, hAv]
  have hPJ3 : matCols p * J3 = matCols ![0, u, t] := by
    apply matCols_mul_eq
    intro j
    fin_cases j
    · simp [J3_col_0]
    · change (matCols p).mulVec (J3.col 1) = ![0, u, t] 1
      rw [J3_col_1, matCols_mulVec_e0]
      simp [p]
    · change (matCols p).mulVec (J3.col 2) = ![0, u, t] 2
      rw [J3_col_2, matCols_mulVec_e1]
      simp [p]
  rw [hAP, hPJ3]


private lemma eq_zero_of_natDegree_eq_one (A : Matrix (Fin 3) (Fin 3) K)
    (hA : IsNilpotentMatrix A) (hr : (minpoly K A).natDegree = 1) : A = 0 := by
  obtain ⟨k, hkpos, hk⟩ := hA
  have hmeq := minpoly_eq_X_pow_of_pow_eq_zero A hk
  have hm : minpoly K A = X := by
    rw [hmeq, hr, pow_one]
  have h := minpoly.aeval K A
  rw [hm] at h
  simpa using h

private lemma J2_sq : (J2 : Matrix (Fin 3) (Fin 3) K) ^ 2 = 0 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma J2_ne_zero : (J2 : Matrix (Fin 3) (Fin 3) K) ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [J2] at this

private lemma minpoly_J2 : minpoly K (J2 : Matrix (Fin 3) (Fin 3) K) = X ^ 2 := by
  have hnil : IsNilpotentMatrix (J2 : Matrix (Fin 3) (Fin 3) K) := ⟨2, by norm_num, J2_sq⟩
  have hmeq := minpoly_eq_X_pow_of_pow_eq_zero (J2 : Matrix (Fin 3) (Fin 3) K) J2_sq
  have hle : (minpoly K (J2 : Matrix (Fin 3) (Fin 3) K)).natDegree ≤ 2 :=
    natDegree_minpoly_le_of_pow_eq_zero _ J2_sq
  have hpos : 0 < (minpoly K (J2 : Matrix (Fin 3) (Fin 3) K)).natDegree :=
    natDegree_minpoly_pos _
  have hne1 : (minpoly K (J2 : Matrix (Fin 3) (Fin 3) K)).natDegree ≠ 1 := by
    intro h1
    have hzero := eq_zero_of_natDegree_eq_one (J2 : Matrix (Fin 3) (Fin 3) K) hnil h1
    exact J2_ne_zero hzero
  have hr : (minpoly K (J2 : Matrix (Fin 3) (Fin 3) K)).natDegree = 2 := by omega
  rw [hmeq, hr]

private lemma J3_cube : (J3 : Matrix (Fin 3) (Fin 3) K) ^ 3 = 0 := by
  rw [pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J3, Matrix.mul_apply, Fin.sum_univ_three]

private lemma J3_ne_zero : (J3 : Matrix (Fin 3) (Fin 3) K) ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [J3] at this

private lemma J3_sq_ne_zero : (J3 : Matrix (Fin 3) (Fin 3) K) ^ 2 ≠ 0 := by
  intro h
  rw [pow_two] at h
  have := congrFun (congrFun h 0) 2
  simp [J3, Matrix.mul_apply, Fin.sum_univ_three] at this

private lemma minpoly_J3 : minpoly K (J3 : Matrix (Fin 3) (Fin 3) K) = X ^ 3 := by
  have hnil : IsNilpotentMatrix (J3 : Matrix (Fin 3) (Fin 3) K) := ⟨3, by norm_num, J3_cube⟩
  have hmeq := minpoly_eq_X_pow_of_pow_eq_zero (J3 : Matrix (Fin 3) (Fin 3) K) J3_cube
  have hle : (minpoly K (J3 : Matrix (Fin 3) (Fin 3) K)).natDegree ≤ 3 :=
    natDegree_minpoly_le_of_pow_eq_zero _ J3_cube
  have hpos : 0 < (minpoly K (J3 : Matrix (Fin 3) (Fin 3) K)).natDegree :=
    natDegree_minpoly_pos _
  have hne1 : (minpoly K (J3 : Matrix (Fin 3) (Fin 3) K)).natDegree ≠ 1 := by
    intro h1
    have hzero := eq_zero_of_natDegree_eq_one (J3 : Matrix (Fin 3) (Fin 3) K) hnil h1
    exact J3_ne_zero hzero
  have hne2 : (minpoly K (J3 : Matrix (Fin 3) (Fin 3) K)).natDegree ≠ 2 := by
    intro h2
    have hpow : (J3 : Matrix (Fin 3) (Fin 3) K) ^ 2 = 0 := by
      have h := minpoly.aeval K (J3 : Matrix (Fin 3) (Fin 3) K)
      rw [hmeq, h2] at h
      simpa using h
    exact J3_sq_ne_zero hpow
  have hr : (minpoly K (J3 : Matrix (Fin 3) (Fin 3) K)).natDegree = 3 := by omega
  rw [hmeq, hr]

private lemma areSimilar_symm {A B : Matrix (Fin 3) (Fin 3) K} (h : AreSimilar A B) :
    AreSimilar B A := by
  obtain ⟨P, hPdet, hP⟩ := h
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPunit
  have hPinvdet : P⁻¹.det ≠ 0 := by
    intro h0
    have hdet1 : P⁻¹.det * P.det = 1 := by
      rw [← Matrix.det_mul, hPinvP, Matrix.det_one]
    rw [h0, zero_mul] at hdet1
    exact one_ne_zero hdet1.symm
  refine ⟨P⁻¹, hPinvdet, ?_⟩
  have hPinvA : P⁻¹ * A = B * P⁻¹ := by
    calc P⁻¹ * A = P⁻¹ * (A * (P * P⁻¹)) := by rw [hPPinv, Matrix.mul_one]
      _ = P⁻¹ * ((A * P) * P⁻¹) := by rw [Matrix.mul_assoc]
      _ = P⁻¹ * ((P * B) * P⁻¹) := by rw [hP]
      _ = (P⁻¹ * P) * B * P⁻¹ := by simp [Matrix.mul_assoc]
      _ = B * P⁻¹ := by rw [hPinvP, Matrix.one_mul]
  exact hPinvA.symm

private lemma areSimilar_trans {A B C : Matrix (Fin 3) (Fin 3) K}
    (h1 : AreSimilar A B) (h2 : AreSimilar B C) : AreSimilar A C := by
  obtain ⟨P, hPdet, hP⟩ := h1
  obtain ⟨Q, hQdet, hQ⟩ := h2
  refine ⟨P * Q, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero hPdet hQdet
  · rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc, hQ, ← Matrix.mul_assoc]

private lemma areSimilar_of_minpoly_eq {A B : Matrix (Fin 3) (Fin 3) K}
    (hA : IsNilpotentMatrix A) (hB : IsNilpotentMatrix B)
    (hmin : minpoly K A = minpoly K B) : AreSimilar A B := by
  have hrB : (minpoly K B).natDegree = (minpoly K A).natDegree := by rw [← hmin]
  have hpos : 0 < (minpoly K A).natDegree := natDegree_minpoly_pos A
  have hle : (minpoly K A).natDegree ≤ 3 := natDegree_minpoly_le_three A
  have hcases : (minpoly K A).natDegree = 1 ∨ (minpoly K A).natDegree = 2 ∨
      (minpoly K A).natDegree = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · have hA0 := eq_zero_of_natDegree_eq_one A hA h1
    have hB0 := eq_zero_of_natDegree_eq_one B hB (by rw [hrB, h1])
    rw [hA0, hB0]
    exact ⟨1, by simp, by simp⟩
  · have hAs := areSimilar_J2_of_natDegree A hA h2
    have hBs := areSimilar_J2_of_natDegree B hB (by rw [hrB, h2])
    exact areSimilar_trans hAs (areSimilar_symm hBs)
  · have hAs := areSimilar_J3_of_natDegree A hA h3
    have hBs := areSimilar_J3_of_natDegree B hB (by rw [hrB, h3])
    exact areSimilar_trans hAs (areSimilar_symm hBs)

private lemma minpoly_eq_of_areSimilar {A B : Matrix (Fin 3) (Fin 3) K}
    (h : AreSimilar A B) : minpoly K A = minpoly K B := by
  obtain ⟨P, hPdet, hP⟩ := h
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPunit
  let e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := Matrix.toLin'OfInv hPPinv hPinvP
  have he_symm : ⇑e.symm = P.mulVec := by
    funext x i
    simp [e, Matrix.toLin'OfInv_symm_apply, Matrix.toLin'_apply]
  have hconj : (e.toLinearMap ∘ₗ (Matrix.toLinAlgEquiv' A) ∘ₗ e.symm.toLinearMap) =
      Matrix.toLinAlgEquiv' B := by
    apply LinearMap.ext
    intro x
    have hx' : (Matrix.toLinAlgEquiv' A) (e.symm x) = e.symm ((Matrix.toLinAlgEquiv' B) x) := by
      rw [Matrix.toLinAlgEquiv'_apply, Matrix.toLinAlgEquiv'_apply, he_symm,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP]
    have hx : e ((Matrix.toLinAlgEquiv' A) (e.symm x)) = (Matrix.toLinAlgEquiv' B) x := by
      rw [hx', LinearEquiv.apply_symm_apply]
    simpa [LinearMap.comp_apply] using hx
  have hmin_end : minpoly K (Matrix.toLinAlgEquiv' A) = minpoly K (Matrix.toLinAlgEquiv' B) := by
    have h1 : minpoly K (e.toLinearMap ∘ₗ (Matrix.toLinAlgEquiv' A) ∘ₗ e.symm.toLinearMap) =
        minpoly K (Matrix.toLinAlgEquiv' A) := by
      have h := minpoly.algEquiv_eq (e.conjAlgEquiv K) (Matrix.toLinAlgEquiv' A)
      rwa [LinearEquiv.conjAlgEquiv_apply] at h
    rw [hconj] at h1
    exact h1.symm
  have hA : minpoly K (Matrix.toLinAlgEquiv' A) = minpoly K A := Matrix.minpoly_toLin' A
  have hB : minpoly K (Matrix.toLinAlgEquiv' B) = minpoly K B := Matrix.minpoly_toLin' B
  exact hA.symm.trans (hmin_end.trans hB)


theorem p1_b : p1_b_stmt := by
  intro K _ A B hA hB
  constructor
  · intro hsim
    exact minpoly_eq_of_areSimilar hsim
  · intro hmin
    exact areSimilar_of_minpoly_eq hA hB hmin


end

end awesome_exams.ma111.midterm.y2022_spring.p1_b
