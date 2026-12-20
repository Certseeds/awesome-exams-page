module

public import awesome_exams.ma103.final.y2023_fall.p7.statement

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2023_fall.p7

open scoped Matrix
open Polynomial

public section

/-! ### Auxiliary lemmas on eigenvectors and diagonalization over an arbitrary field -/

private lemma exists_eigenvector_of_root {K : Type*} [Field K]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    {lam : K} (hroot : A.charpoly.eval lam = 0) :
    ∃ v : Fin n → K, v ≠ 0 ∧ Matrix.mulVec A v = lam • v := by
  have hdet : (Matrix.scalar (Fin n) lam - A).det = 0 := by
    rw [← Matrix.eval_charpoly A lam]
    exact hroot
  obtain ⟨v, hv_ne, hvzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv_ne, ?_⟩
  have hscalar : Matrix.mulVec (Matrix.scalar (Fin n) lam) v = lam • v := by
    ext i
    rw [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [Matrix.sub_mulVec, hscalar] at hvzero
  have hzero : lam • v - Matrix.mulVec A v = 0 := hvzero
  rw [sub_eq_zero] at hzero
  exact hzero.symm

private lemma aeval_mulVec {K : Type*} [Field K]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    {μ : K} {v : Fin n → K} (hv : Matrix.mulVec A v = μ • v)
    (p : Polynomial K) :
    Matrix.mulVec (Polynomial.aeval A p) v = p.eval μ • v := by
  induction p using Polynomial.induction_on with
  | C a =>
      rw [Polynomial.aeval_C, Polynomial.eval_C]
      rw [show algebraMap K (Matrix (Fin n) (Fin n) K) a =
          a • (1 : Matrix (Fin n) (Fin n) K) from Algebra.algebraMap_eq_smul_one a]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  | add p q hp hq =>
      rw [Polynomial.aeval_add, Polynomial.eval_add, Matrix.add_mulVec, hp, hq, add_smul]
  | monomial m a ih =>
      have hpoly : Polynomial.C a * X ^ (m + 1) =
          (Polynomial.C a * X ^ m) * X := by ring
      rw [hpoly]
      rw [Polynomial.aeval_mul, Polynomial.aeval_X]
      rw [← Matrix.mulVec_mulVec v (Polynomial.aeval A (Polynomial.C a * X ^ m)) A]
      rw [hv, Matrix.mulVec_smul, ih, smul_smul]
      have hscalar : μ * Polynomial.eval μ (Polynomial.C a * X ^ m) =
          Polynomial.eval μ ((Polynomial.C a * X ^ m) * X) := by
        simp only [Polynomial.eval_mul, Polynomial.eval_X]
        ring
      rw [hscalar]

private lemma conj_mul {K : Type*} [Field K]
    {n : ℕ} {P A B : Matrix (Fin n) (Fin n) K}
    (hPunit : IsUnit P.det) :
    (P⁻¹ * A * P) * (P⁻¹ * B * P) = P⁻¹ * (A * B) * P := by
  have hPmul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
  have h2 : P * (P⁻¹ * B * P) = B * P := by
    rw [Matrix.mul_assoc P⁻¹ B P, ← Matrix.mul_assoc P P⁻¹ (B * P),
      hPmul, Matrix.one_mul]
  calc
    (P⁻¹ * A * P) * (P⁻¹ * B * P)
        = (P⁻¹ * A) * (P * (P⁻¹ * B * P)) := by
          rw [Matrix.mul_assoc (P⁻¹ * A) P (P⁻¹ * B * P)]
    _ = (P⁻¹ * A) * (B * P) := by rw [h2]
    _ = P⁻¹ * (A * (B * P)) := by rw [Matrix.mul_assoc P⁻¹ A (B * P)]
    _ = P⁻¹ * ((A * B) * P) := by rw [Matrix.mul_assoc A B P]
    _ = P⁻¹ * (A * B) * P := by rw [← Matrix.mul_assoc P⁻¹ (A * B) P]

private lemma diagonal_conj_commutes {K : Type*} [Field K] {n : ℕ}
    {A B P : Matrix (Fin n) (Fin n) K} {lam : Fin n → K}
    (hPunit : IsUnit P.det)
    (hAconv : P⁻¹ * A * P = Matrix.diagonal lam)
    (hcomm : A * B = B * A) :
    Matrix.diagonal lam * (P⁻¹ * B * P) =
      (P⁻¹ * B * P) * Matrix.diagonal lam := by
  rw [← hAconv]
  rw [conj_mul hPunit, conj_mul hPunit, hcomm]

private lemma commute_diagonal_isDiag {K : Type*} [Field K] {n : ℕ} {lam : Fin n → K}
    (hlam_inj : Function.Injective lam) {C : Matrix (Fin n) (Fin n) K}
    (hcomm : Matrix.diagonal lam * C = C * Matrix.diagonal lam) :
    Matrix.IsDiag C := by
  intro i j hij
  have h := congrFun (congrFun hcomm i) j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  have hne : lam i ≠ lam j := by
    intro heq
    exact hij (hlam_inj heq)
  have hmul : (lam i - lam j) * C i j = 0 := by
    have h' : lam i * C i j - C i j * lam j = 0 := sub_eq_zero.mpr h
    calc
      (lam i - lam j) * C i j = lam i * C i j - C i j * lam j := by ring
      _ = 0 := h'
  rcases mul_eq_zero.mp hmul with hsub | hC
  · exact absurd (sub_eq_zero.mp hsub) hne
  · exact hC

private lemma exists_interpolating_poly {K : Type*} [Field K] {n : ℕ}
    (lam : Fin n → K) (hlam_inj : Function.Injective lam) (ν : Fin n → K) :
    ∃ g : Polynomial K, g.natDegree ≤ n - 1 ∧ ∀ i, g.eval (lam i) = ν i := by
  classical
  let g : Polynomial K := Lagrange.interpolate Finset.univ lam ν
  have hinj : Set.InjOn lam ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    intro i _ j _ h
    exact hlam_inj h
  refine ⟨g, ?_, ?_⟩
  · have hdeg : g.degree < (Finset.univ : Finset (Fin n)).card :=
      Lagrange.degree_interpolate_lt (s := Finset.univ) (v := lam) (r := ν) hinj
    have hdeg' : g.degree < (n : WithBot ℕ) := by
      simpa using hdeg
    by_cases hg : g = 0
    · rw [hg]
      simp
    · have hnat : g.natDegree < n := by
        rw [Polynomial.degree_eq_natDegree hg] at hdeg'
        exact_mod_cast hdeg'
      omega
  · intro i
    exact Lagrange.eval_interpolate_at_node (s := Finset.univ) (v := lam) (r := ν)
      hinj (Finset.mem_univ i)

private lemma eigenbasis_data {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K)
    (hsplit : A.charpoly.Splits) (hnodup : A.charpoly.roots.Nodup) :
    ∃ (lam : Fin n → K) (v : Fin n → Fin n → K)
      (P : Matrix (Fin n) (Fin n) K),
      Function.Injective lam ∧
      (∀ i, v i ≠ 0 ∧ Matrix.mulVec A (v i) = lam i • v i) ∧
      (∀ r c, P r c = v c r) ∧
      IsUnit P.det ∧
      P⁻¹ * A * P = Matrix.diagonal lam := by
  classical
  let s : Finset K := A.charpoly.roots.toFinset
  have hroots_card : A.charpoly.roots.card = n := by
    have hdeg := hsplit.natDegree_eq_card_roots
    rw [← hdeg, Matrix.charpoly_natDegree_eq_dim]
    simp
  have hs_card : s.card = n := by
    dsimp [s]
    rw [Multiset.toFinset_card_of_nodup hnodup]
    exact hroots_card
  have hfincard : Fintype.card s = n := by
    rw [Fintype.card_coe]
    exact hs_card
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hfincard).symm
  let lam : Fin n → K := fun i => (e i).val
  have hlam_inj : Function.Injective lam := by
    intro i j h
    apply e.injective
    exact Subtype.ext h
  have hroot_i : ∀ i, A.charpoly.eval (lam i) = 0 := by
    intro i
    have hmem_s : (e i).val ∈ s := (e i).2
    have hmem_roots : (e i).val ∈ A.charpoly.roots := by
      exact Multiset.mem_toFinset.mp hmem_s
    have hr := Polynomial.isRoot_of_mem_roots hmem_roots
    simpa [Polynomial.IsRoot] using hr
  have hexists : ∀ i, ∃ v : Fin n → K,
      v ≠ 0 ∧ Matrix.mulVec A v = lam i • v :=
    fun i => exists_eigenvector_of_root (hroot_i i)
  choose v hv_ne hv_eig using hexists
  let P : Matrix (Fin n) (Fin n) K := fun r c => v c r
  have hLI : LinearIndependent K v := by
    refine Module.End.eigenvectors_linearIndependent'
      (Matrix.mulVecLin A) lam hlam_inj v ?_
    intro i
    refine ⟨?_, hv_ne i⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    exact hv_eig i
  have hLIcol : LinearIndependent K P.col := by
    have hPcol : P.col = v := by
      funext i r
      rfl
    rw [hPcol]
    exact hLI
  have hPdet_ne : P.det ≠ 0 := by
    have hN := Matrix.Nonsingular.of_linearIndependent_col hLIcol
    exact Matrix.nonsingular_iff_det_ne_zero.mp hN
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet_ne
  have hAP : A * P = P * Matrix.diagonal lam := by
    ext r c
    calc
      (A * P) r c = (Matrix.mulVec A (v c)) r := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      _ = (lam c • v c) r := by rw [hv_eig c]
      _ = (P * Matrix.diagonal lam) r c := by
        rw [Matrix.mul_diagonal]
        simp [P, Pi.smul_apply, smul_eq_mul]
        ring
  have hAconv : P⁻¹ * A * P = Matrix.diagonal lam := by
    calc
      P⁻¹ * A * P = P⁻¹ * (A * P) := by rw [Matrix.mul_assoc]
      _ = P⁻¹ * (P * Matrix.diagonal lam) := by rw [hAP]
      _ = (P⁻¹ * P) * Matrix.diagonal lam := by rw [← Matrix.mul_assoc]
      _ = 1 * Matrix.diagonal lam := by rw [Matrix.nonsing_inv_mul P hPunit]
      _ = Matrix.diagonal lam := by rw [Matrix.one_mul]
  refine ⟨lam, v, P, hlam_inj, ?_, ?_, hPunit, hAconv⟩
  · intro i
    exact ⟨hv_ne i, hv_eig i⟩
  · intro r c
    rfl

private lemma eq_of_mulVec_cols_eq {K : Type*} [Field K] {n : ℕ}
    {M N P : Matrix (Fin n) (Fin n) K} (hPunit : IsUnit P.det)
    (h : ∀ i, Matrix.mulVec M (P.col i) = Matrix.mulVec N (P.col i)) :
    M = N := by
  have hMP : M * P = N * P := by
    ext r i
    have hi := congrFun (h i) r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hi
  have hPmul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
  calc
    M = M * 1 := by rw [Matrix.mul_one]
    _ = M * (P * P⁻¹) := by rw [hPmul]
    _ = (M * P) * P⁻¹ := by rw [Matrix.mul_assoc]
    _ = (N * P) * P⁻¹ := by rw [hMP]
    _ = N * (P * P⁻¹) := by rw [Matrix.mul_assoc]
    _ = N * 1 := by rw [hPmul]
    _ = N := by rw [Matrix.mul_one]

private lemma commuting_eq_aeval {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K)
    (hsplit : A.charpoly.Splits) (hnodup : A.charpoly.roots.Nodup)
    (hcomm : A * B = B * A) :
    ∃ g : Polynomial K, g.natDegree ≤ n - 1 ∧ B = Polynomial.aeval A g := by
  rcases eigenbasis_data A hsplit hnodup with
    ⟨lam, v, P, hlam_inj, hv, hPdef, hPunit, hAconv⟩
  let C : Matrix (Fin n) (Fin n) K := P⁻¹ * B * P
  have hDC : Matrix.diagonal lam * C = C * Matrix.diagonal lam :=
    diagonal_conj_commutes hPunit hAconv hcomm
  have hCdiag : Matrix.IsDiag C := commute_diagonal_isDiag hlam_inj hDC
  let ν : Fin n → K := Matrix.diag C
  have hCeq : C = Matrix.diagonal ν :=
    (Matrix.IsDiag.diagonal_diag hCdiag).symm
  have hPmulleft : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
  have hBP : B * P = P * C := by
    dsimp [C]
    calc
      B * P = (P * P⁻¹) * (B * P) := by
        rw [hPmulleft, Matrix.one_mul]
      _ = P * (P⁻¹ * (B * P)) := by rw [Matrix.mul_assoc]
      _ = P * ((P⁻¹ * B) * P) := by rw [Matrix.mul_assoc P⁻¹ B P]
  have hBvec : ∀ i, Matrix.mulVec B (v i) = ν i • v i := by
    intro i
    funext r
    calc
      (Matrix.mulVec B (v i)) r = (B * P) r i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hPdef]
      _ = (P * C) r i := by rw [hBP]
      _ = (P * Matrix.diagonal ν) r i := by rw [hCeq]
      _ = P r i * ν i := by rw [Matrix.mul_diagonal]
      _ = (ν i • v i) r := by
        simp [hPdef, Pi.smul_apply, smul_eq_mul, mul_comm]
  rcases exists_interpolating_poly lam hlam_inj ν with ⟨g, hgdeg, hgval⟩
  refine ⟨g, hgdeg, ?_⟩
  have hcol : ∀ i, Matrix.mulVec B (P.col i) =
      Matrix.mulVec (Polynomial.aeval A g) (P.col i) := by
    intro i
    have hPcol : P.col i = v i := by
      funext r
      exact hPdef r i
    rw [hPcol, hBvec i, aeval_mulVec (hv i).2 g, hgval i]
  exact eq_of_mulVec_cols_eq hPunit hcol

/-! ### Auxiliary lemmas for taking real parts of complex polynomials -/

private lemma toComplex_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    toComplex (A * B) = toComplex A * toComplex B :=
  (RingHom.mapMatrix Complex.ofRealHom).map_mul A B

private lemma toComplex_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    toComplex (A ^ k) = (toComplex A) ^ k :=
  (RingHom.mapMatrix Complex.ofRealHom).map_pow A k

private noncomputable def realPartPoly (g : Polynomial ℂ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (g.natDegree + 1), Polynomial.C (g.coeff k).re * Polynomial.X ^ k

private lemma realPartPoly_natDegree_le (g : Polynomial ℂ) :
    (realPartPoly g).natDegree ≤ g.natDegree := by
  unfold realPartPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.fold_max_le _ |>.mpr ⟨Nat.zero_le _, ?_⟩
  intro k hk
  have hk' : k ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (Polynomial.natDegree_C_mul_X_pow_le (g.coeff k).re k).trans hk'

private lemma aeval_realPartPoly_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (g : Polynomial ℂ) (i j : Fin n) :
    (Polynomial.aeval A (realPartPoly g)) i j =
      ((Polynomial.aeval (toComplex A) g) i j).re := by
  have hg : g = ∑ k ∈ Finset.range (g.natDegree + 1),
      Polynomial.C (g.coeff k) * Polynomial.X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow g
  conv_rhs => rw [hg]
  rw [realPartPoly, map_sum, map_sum]
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [← toComplex_pow A k]
  simp [toComplex, Complex.mul_re]

private lemma commuting_complex_eq_real_aeval {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : HasNDistinctComplexEigenvalues A) (hcomm : A * B = B * A) :
    ∃ f : Polynomial ℝ, f.natDegree ≤ n - 1 ∧ B = Polynomial.aeval A f := by
  have hcommC : toComplex A * toComplex B = toComplex B * toComplex A := by
    rw [← toComplex_mul, hcomm, toComplex_mul]
  rcases commuting_eq_aeval (toComplex A) (toComplex B)
      (IsAlgClosed.splits _) hA hcommC with ⟨g, hgdeg, hBg⟩
  refine ⟨realPartPoly g, (realPartPoly_natDegree_le g).trans hgdeg, ?_⟩
  ext i j
  have hij : ((toComplex B) i j).re = ((Polynomial.aeval (toComplex A) g) i j).re := by
    rw [hBg]
  rw [aeval_realPartPoly_apply, ← hij]
  simp [toComplex]

/-! ### Main results -/

theorem p7_a : p7_a_stmt := by
  unfold p7_a_stmt
  intro n A B hA hcomm
  rcases Nat.eq_zero_or_pos n with hn0 | _
  · subst hn0
    refine ⟨1, B, ?_, ?_, ?_⟩
    · simp
    · intro i j _
      exact Fin.elim0 i
    · ext i j
      exact Fin.elim0 i
  · rcases eigenbasis_data A hA.1 hA.2 with
      ⟨lam, v, P, hlam_inj, hv, hPdef, hPunit, hAconv⟩
    let C : Matrix (Fin n) (Fin n) ℝ := P⁻¹ * B * P
    have hDC : Matrix.diagonal lam * C = C * Matrix.diagonal lam :=
      diagonal_conj_commutes hPunit hAconv hcomm
    have hCdiag : Matrix.IsDiag C := commute_diagonal_isDiag hlam_inj hDC
    exact ⟨P, C, hPunit, hCdiag, rfl⟩

theorem p7_b : p7_b_stmt := by
  unfold p7_b_stmt
  intro A B hA hcomm
  rcases commuting_eq_aeval (n := 3) A B hA.1 hA.2 hcomm with
    ⟨g, hdeg, hB⟩
  refine ⟨g, ?_, hB⟩
  simpa using hdeg

theorem p7_c : p7_c_stmt := by
  unfold p7_c_stmt
  intro n _ A B hA hcomm
  exact commuting_eq_aeval A B hA.1 hA.2 hcomm

theorem p7 : p7_stmt := ⟨p7_a, p7_b, p7_c⟩

/-! ### Additional complex-eigenvalue results -/

theorem p7_complex_a : p7_complex_a_stmt := by
  unfold p7_complex_a_stmt
  intro n A B hA hcomm
  have hcommC : toComplex A * toComplex B = toComplex B * toComplex A := by
    rw [← toComplex_mul, hcomm, toComplex_mul]
  rcases eigenbasis_data (toComplex A) (IsAlgClosed.splits _) hA with
    ⟨lam, v, P, hlam_inj, hv, hPdef, hPunit, hAconv⟩
  let C : Matrix (Fin n) (Fin n) ℂ := P⁻¹ * toComplex B * P
  have hDC : Matrix.diagonal lam * C = C * Matrix.diagonal lam :=
    diagonal_conj_commutes hPunit hAconv hcommC
  have hCdiag : Matrix.IsDiag C := commute_diagonal_isDiag hlam_inj hDC
  exact ⟨P, C, hPunit, hCdiag, rfl⟩

theorem p7_complex_b : p7_complex_b_stmt := by
  unfold p7_complex_b_stmt
  intro A B hA hcomm
  rcases commuting_complex_eq_real_aeval (n := 3) A B hA hcomm with
    ⟨g, hdeg, hB⟩
  refine ⟨g, ?_, hB⟩
  simpa using hdeg

theorem p7_complex_c : p7_complex_c_stmt := by
  unfold p7_complex_c_stmt
  intro n _ A B hA hcomm
  exact commuting_complex_eq_real_aeval A B hA hcomm

theorem p7_complex : p7_complex_stmt := ⟨p7_complex_a, p7_complex_b, p7_complex_c⟩

end

end awesome_exams.ma103.final.y2023_fall.p7
