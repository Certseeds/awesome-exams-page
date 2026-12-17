module

public import awesome_exams.ma111.final.y2024_spring.p6_4.statement
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

open scoped Matrix

namespace awesome_exams.ma111.final.y2024_spring.p6_4

public section

open Finset
open scoped PowerSeries

/-! ## nilpotent logarithm -/

private theorem nilpotencyClass_le_of_pow_eq_zero {R : Type*} [Zero R] [Pow R ℕ] {x : R} {n : ℕ}
    (h : x ^ n = 0) : nilpotencyClass x ≤ n := by
  rw [nilpotencyClass]
  exact Nat.sInf_le h

private noncomputable def nilLog {A : Type*} [Ring A] [Module ℚ A] (a : A) : A :=
  ∑ i ∈ range (nilpotencyClass (a - 1)), ((-1 : ℚ) ^ (i + 1) / i) • (a - 1) ^ i

private theorem nilLog_eq_sum {A : Type*} [Ring A] [Module ℚ A] {a : A} {n : ℕ}
    (hn : (a - 1) ^ n = 0) :
    nilLog a = ∑ i ∈ range n, ((-1 : ℚ) ^ (i + 1) / i) • (a - 1) ^ i := by
  classical
  rw [nilLog]
  apply Finset.sum_subset (Finset.range_mono (nilpotencyClass_le_of_pow_eq_zero hn))
  intro i _ hni
  rw [Finset.mem_range, not_lt] at hni
  rw [pow_eq_zero_of_le hni (pow_nilpotencyClass ⟨n, hn⟩), smul_zero]

private theorem isNilpotent_nilLog {A : Type*} [Ring A] [Module ℚ A] {a : A}
    (ha : IsNilpotent (a - 1)) : IsNilpotent (nilLog a) := by
  rw [nilLog]
  apply Commute.isNilpotent_sum
  · intro i _
    by_cases hi : i = 0
    · simp [hi]
    · exact (ha.pow_of_pos hi).smul _
  · intro i j _ _
    exact (((Commute.refl (a - 1)).pow_pow i j).smul_left _).smul_right _

private theorem map_nilLog {A B F : Type*} [Ring A] [Module ℚ A] [Ring B] [Module ℚ B]
    [FunLike F A B] [RingHomClass F A B] {a : A} (ha : IsNilpotent (a - 1)) (f : F) :
    f (nilLog a) = nilLog (f a) := by
  obtain ⟨n, hn⟩ := ha
  have hn' : (f a - 1) ^ n = 0 := by simpa using congrArg f hn
  simp [nilLog_eq_sum hn, nilLog_eq_sum hn', map_rat_smul]

/-! ## power series evaluation at nilpotent constant -/

private theorem hasSubst_C {R : Type*} [CommRing R] {x : R} (hx : IsNilpotent x) :
    PowerSeries.HasSubst (PowerSeries.C x) := by
  simpa only [PowerSeries.HasSubst, ← PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_C]
    using hx

private theorem subst_one' {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {τ : Type*} {a : MvPowerSeries τ S} (ha : PowerSeries.HasSubst a) :
    PowerSeries.subst a (1 : PowerSeries R) = 1 := by
  rw [show (1 : PowerSeries R) = ((1 : Polynomial R) : PowerSeries R) by simp,
    PowerSeries.subst_coe ha, map_one]

private theorem subst_eq_aeval_trunc_of_pow_eq_zero {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {τ : Type*} {a : MvPowerSeries τ S} {n : ℕ}
    (hn : a ^ n = 0) (f : R⟦X⟧) :
    PowerSeries.subst a f = Polynomial.aeval a (PowerSeries.trunc n f) := by
  have ha : PowerSeries.HasSubst a := IsNilpotent.map ⟨n, hn⟩ MvPowerSeries.constantCoeff
  conv_lhs => rw [PowerSeries.eq_X_pow_mul_shift_add_trunc n f]
  rw [PowerSeries.subst_add ha, PowerSeries.subst_mul ha, PowerSeries.subst_pow ha,
    PowerSeries.subst_X ha, hn, zero_mul, zero_add, PowerSeries.subst_coe ha]

private theorem subst_C_eq_C_aeval_trunc {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {x : S} {n : ℕ} (hn : x ^ n = 0) (f : R⟦X⟧) :
    PowerSeries.subst (PowerSeries.C x) f =
      PowerSeries.C (Polynomial.aeval x (PowerSeries.trunc n f)) := by
  rw [subst_eq_aeval_trunc_of_pow_eq_zero (n := n) (a := PowerSeries.C x)
    (by rw [← map_pow, hn, map_zero])]
  simpa only [IsScalarTower.toAlgHom_apply, PowerSeries.algebraMap_eq] using
    Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom R S S⟦X⟧) x (PowerSeries.trunc n f)

private theorem aeval_trunc (n : ℕ) {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    (f : R⟦X⟧) (x : A) :
    Polynomial.aeval x (PowerSeries.trunc n f) =
      ∑ i ∈ range n, PowerSeries.coeff i f • x ^ i := by
  rw [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range x (algebraMap R A) n f]
  simp [Algebra.smul_def]

private theorem subst_C_exp {A : Type*} [CommRing A] [Algebra ℚ A] {a : A} (ha : IsNilpotent a) :
    PowerSeries.subst (PowerSeries.C a) (PowerSeries.exp A) =
      PowerSeries.C (IsNilpotent.exp a) := by
  obtain ⟨n, hn⟩ := ha
  rw [subst_C_eq_C_aeval_trunc hn, IsNilpotent.exp_eq_sum hn]
  congr 1
  rw [aeval_trunc]
  simp [PowerSeries.coeff_exp, Algebra.smul_def]

private theorem subst_C_log {A : Type*} [CommRing A] [Algebra ℚ A] {a : A} (ha : IsNilpotent a) :
    PowerSeries.subst (PowerSeries.C a) (PowerSeries.log A) =
      PowerSeries.C (nilLog (1 + a)) := by
  obtain ⟨n, hn⟩ := ha
  rw [subst_C_eq_C_aeval_trunc hn, nilLog_eq_sum (n := n) (by simpa using hn)]
  congr 1
  rw [aeval_trunc]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0 <;> simp [PowerSeries.coeff_log, hi, Algebra.smul_def]

open scoped IsMulCommutative in
private theorem exp_log_comm {A : Type*} [CommRing A] [Algebra ℚ A]
    {a : A} (ha : IsNilpotent (a - 1)) : IsNilpotent.exp (nilLog a) = a := by
  have hC : PowerSeries.HasSubst (PowerSeries.C (a - 1)) := hasSubst_C ha
  have h := PowerSeries.subst_comp_subst_apply
    (R := A) (PowerSeries.HasSubst.log (A := A)) hC (PowerSeries.exp A)
  rw [PowerSeries.subst_exp_log, PowerSeries.subst_add hC,
    subst_one' hC, PowerSeries.subst_X hC] at h
  apply PowerSeries.C_injective
  simpa only [← map_one PowerSeries.C, ← map_add PowerSeries.C,
    subst_C_log ha, add_sub_cancel,
    subst_C_exp (isNilpotent_nilLog ha)] using h.symm

open scoped IsMulCommutative in
private theorem nilLog_exp {A : Type*} [Ring A] [Algebra ℚ A] {a : A}
    (ha : IsNilpotent (a - 1)) : IsNilpotent.exp (nilLog a) = a := by
  let S := Algebra.adjoin ℚ ({a} : Set A)
  let x : S := ⟨a, Algebra.subset_adjoin (by simp)⟩
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin_singleton ℚ a
  have hx : (S.val : S →ₐ[ℚ] A) x = a := rfl
  have hxnil : IsNilpotent (x - 1) :=
    (IsNilpotent.map_iff (f := S.val) Subtype.val_injective).mp (by
      simpa only [map_sub, map_one, hx] using ha)
  have h := congrArg S.val (exp_log_comm hxnil)
  simpa only [IsNilpotent.map_exp (isNilpotent_nilLog hxnil) S.val,
    map_nilLog hxnil S.val, hx] using h

private theorem exists_basis_apply_eq_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : Module.End K V}
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) :
    ∃ (b : Module.Basis (Fin (Module.finrank K V)) K V) (d : Fin (Module.finrank K V) → K),
      ∀ i, f (b i) = d i • b i := by
  classical
  have hint : DirectSum.IsInternal f.eigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep hf
  let b₀ := hint.collectedBasis fun μ ↦ Module.Basis.ofVectorSpace K (f.eigenspace μ)
  let e := b₀.indexEquiv (Module.finBasis K V)
  refine ⟨b₀.reindex e, fun i ↦ (e.symm i).1, fun i ↦ ?_⟩
  rw [Module.Basis.reindex_apply]
  exact Module.End.mem_eigenspace_iff.1 (hint.collectedBasis_mem _ (e.symm i))

open scoped IsMulCommutative in
private theorem semisimple_matrix_log {n : ℕ} {S U : Matrix (Fin n) (Fin n) ℂ}
    (hS : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' S))
    (hSun : IsUnit S) (hUS : Commute U S) :
    ∃ L : Matrix (Fin n) (Fin n) ℂ, NormedSpace.exp L = S ∧ Commute L U := by
  classical
  let V := Fin n → ℂ
  let s : Module.End ℂ V := Matrix.toLinAlgEquiv' S
  have hspan : ⨆ μ : ℂ, s.eigenspace μ = ⊤ :=
    Module.End.IsSemisimple.iSup_eigenspace_eq_top hS
  obtain ⟨b, d, hb⟩ := exists_basis_apply_eq_smul hspan
  let ec : Fin (Module.finrank ℂ V) ≃ Fin n :=
    finCongr (Module.finrank_fin_fun (R := ℂ) (n := n))
  let b' : Module.Basis (Fin n) ℂ V := b.reindex ec
  let d' : Fin n → ℂ := fun i => d (ec.symm i)
  have hb' : ∀ i, s (b' i) = d' i • b' i := by
    intro i
    have hbi : b' i = b (ec.symm i) := Module.Basis.reindex_apply b ec i
    rw [hbi]
    exact hb (ec.symm i)
  let eM : V ≃ₗ[ℂ] V := b'.equivFun.symm
  let P : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrixAlgEquiv' (eM : V →ₗ[ℂ] V)
  have hP_toLin : Matrix.toLinAlgEquiv' P = (eM : V →ₗ[ℂ] V) := by
    dsimp only [P]
    exact Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' (eM : V →ₗ[ℂ] V)
  have heM_single : ∀ j : Fin n, eM (Pi.single j 1) = b' j := by
    intro j
    dsimp only [eM]
    have h : b'.equivFun (b' j) = Pi.single j 1 := by
      rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_eq_pi_single]
    rw [← h]
    exact LinearEquiv.symm_apply_apply b'.equivFun (b' j)
  have hP_single : ∀ j : Fin n, P *ᵥ Pi.single j 1 = b' j := by
    intro j
    rw [← Matrix.toLinAlgEquiv'_apply, hP_toLin]
    exact heM_single j
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d'
  have hD_apply : ∀ j : Fin n,
      (Matrix.toLinAlgEquiv' D) (Pi.single j 1) = d' j • Pi.single j 1 := by
    intro j
    dsimp only [D]
    rw [Matrix.toLinAlgEquiv'_apply, Matrix.diagonal_mulVec_single]
    ext i
    by_cases hij : i = j <;> simp [hij]
  have hPunit : IsUnit P := by
    have heM : IsUnit (eM : V →ₗ[ℂ] V) := by
      refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv eM, ?_⟩
      rfl
    exact heM.map LinearMap.toMatrixAlgEquiv'
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hPunit
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hPinP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  have hPinvunit : IsUnit P⁻¹ := ⟨⟨P⁻¹, P, hPinP, hPP⟩, rfl⟩
  have hSP : S * P = P * D := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul, map_mul, hP_toLin]
    change s * (eM : V →ₗ[ℂ] V) = (eM : V →ₗ[ℂ] V) * Matrix.toLinAlgEquiv' D
    apply Module.Basis.ext (Pi.basisFun ℂ (Fin n))
    intro j
    rw [Pi.basisFun_apply]
    have hL : (s * (eM : V →ₗ[ℂ] V)) (Pi.single j 1) = d' j • b' j := by
      change s (eM (Pi.single j 1)) = d' j • b' j
      rw [heM_single j]
      exact hb' j
    have hR : ((eM : V →ₗ[ℂ] V) * Matrix.toLinAlgEquiv' D) (Pi.single j 1) = d' j • b' j := by
      change eM ((Matrix.toLinAlgEquiv' D) (Pi.single j 1)) = d' j • b' j
      rw [hD_apply j, map_smul, heM_single j]
    rw [hL, hR]
  have hS_eq : S = P * D * P⁻¹ := by
    calc S = S * 1 := by rw [Matrix.mul_one]
      _ = S * (P * P⁻¹) := by rw [hPP]
      _ = (S * P) * P⁻¹ := by rw [Matrix.mul_assoc]
      _ = (P * D) * P⁻¹ := by rw [hSP]
      _ = P * D * P⁻¹ := rfl
  have hD_eq : D = P⁻¹ * S * P := by
    calc D = (P⁻¹ * P) * D * (P⁻¹ * P) := by rw [hPinP, Matrix.one_mul, Matrix.mul_one]
      _ = P⁻¹ * (P * D * P⁻¹) * P := by noncomm_ring
      _ = P⁻¹ * S * P := by rw [← hS_eq]
  have hDunit : IsUnit D := by
    rw [hD_eq]
    exact (hPinvunit.mul hSun).mul hPunit
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hDunit
  have hdne : ∀ i, d' i ≠ 0 := by
    have hprod : (∏ i, d' i) ≠ 0 := by
      rw [← Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mp hDdet
    intro i
    exact Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  let D' : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => Complex.log (d' i)
  let L : Matrix (Fin n) (Fin n) ℂ := P * D' * P⁻¹
  have hD'_exp : NormedSpace.exp D' = D := by
    dsimp only [D', D]
    rw [Matrix.exp_diagonal, Pi.exp_def]
    congr 1
    funext i
    rw [← Complex.exp_eq_exp_ℂ]
    exact Complex.exp_log (hdne i)
  have hExpL : NormedSpace.exp L = S := by
    dsimp only [L]
    rw [Matrix.exp_conj P D' hPunit, hD'_exp]
    exact hS_eq.symm
  let U' : Matrix (Fin n) (Fin n) ℂ := P⁻¹ * U * P
  have hU'D : Commute U' D := by
    change U' * D = D * U'
    dsimp only [U']
    rw [hD_eq]
    calc
      (P⁻¹ * U * P) * (P⁻¹ * S * P) = P⁻¹ * U * (P * P⁻¹) * S * P := by noncomm_ring
      _ = P⁻¹ * U * S * P := by rw [hPP, Matrix.mul_one]
      _ = P⁻¹ * (U * S) * P := by noncomm_ring
      _ = P⁻¹ * (S * U) * P := by rw [hUS.eq]
      _ = P⁻¹ * S * U * P := by noncomm_ring
      _ = (P⁻¹ * S * P) * (P⁻¹ * U * P) := by
            rw [show (P⁻¹ * S * P) * (P⁻¹ * U * P) = P⁻¹ * S * (P * P⁻¹) * U * P by
              noncomm_ring, hPP, Matrix.mul_one]
  have hU'D_entries (i j : Fin n) : U' i j * d' j = d' i * U' i j := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hU'D.eq
    dsimp only [U'] at h
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    simp only [D, Matrix.diagonal_apply] at h
    rw [Finset.sum_eq_single j] at h
    · rw [Finset.sum_eq_single i] at h
      · simpa using h
      · intro k _ hk; simp [show i ≠ k from fun hk' => hk hk'.symm]
      · intro h'; simp at h'
    · intro k _ hk; simp [hk]
    · intro h'; simp at h'
  have hU'_zero : ∀ i j : Fin n, d' i ≠ d' j → U' i j = 0 := by
    intro i j hij
    set A := U' i j with hA
    have h := hU'D_entries i j
    have hsub : (d' i - d' j) * A = 0 := by
      rw [sub_mul, mul_comm (d' j) A, h, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hij)
  have hD'U' : D' * U' = U' * D' := by
    ext i j
    by_cases hij : d' i = d' j
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [D', Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp [hij, mul_comm]
      · intro k _ hk; simp [hk]
      · intro h'; simp at h'
      · intro k _ hk; simp [show i ≠ k from fun hk' => hk hk'.symm]
      · intro h'; simp at h'
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      simp [D', Matrix.diagonal_apply, hU'_zero i j hij]
  have hU_eq : P * U' * P⁻¹ = U := by
    dsimp only [U']
    calc P * (P⁻¹ * U * P) * P⁻¹ = (P * P⁻¹) * U * (P * P⁻¹) := by noncomm_ring
      _ = U := by rw [hPP, Matrix.one_mul, Matrix.mul_one]
  refine ⟨L, hExpL, ?_⟩
  change L * U = U * L
  dsimp only [L]
  rw [← hU_eq]
  calc
    (P * D' * P⁻¹) * (P * U' * P⁻¹) = P * D' * (P⁻¹ * P) * U' * P⁻¹ := by noncomm_ring
    _ = P * D' * U' * P⁻¹ := by rw [hPinP, Matrix.mul_one]
    _ = P * (D' * U') * P⁻¹ := by noncomm_ring
    _ = P * (U' * D') * P⁻¹ := by rw [hD'U']
    _ = P * U' * D' * P⁻¹ := by noncomm_ring
    _ = (P * U' * P⁻¹) * (P * D' * P⁻¹) := by
          rw [show (P * U' * P⁻¹) * (P * D' * P⁻¹) = P * U' * (P⁻¹ * P) * D' * P⁻¹ by
            noncomm_ring, hPinP, Matrix.mul_one]

private theorem normedSpace_exp_eq_sum_of_pow_eq_zero {𝕂 A : Type*} [Field 𝕂] [CharZero 𝕂]
    [Ring A] [Algebra 𝕂 A] [TopologicalSpace A] [IsTopologicalRing A] {a : A} {n : ℕ}
    (ha : a ^ n = 0) :
    NormedSpace.exp a = ∑ i ∈ Finset.range n, (i.factorial : 𝕂)⁻¹ • a ^ i := by
  rw [NormedSpace.exp_eq_tsum 𝕂]
  exact tsum_eq_sum fun i hi => by
    rw [pow_eq_zero_of_le (by simpa using hi) ha, smul_zero]

private theorem normedSpace_exp_eq_exp {A : Type*} [Ring A] [Algebra ℚ A] [TopologicalSpace A]
    [IsTopologicalRing A] {a : A} (ha : IsNilpotent a) :
    NormedSpace.exp a = IsNilpotent.exp a := by
  obtain ⟨n, hn⟩ := ha
  rw [normedSpace_exp_eq_sum_of_pow_eq_zero (𝕂 := ℚ) hn, IsNilpotent.exp_eq_sum hn]

private theorem commute_nilLog {A : Type*} [Ring A] [Module ℚ A] {a u : A}
    (ha : Commute a (u - 1)) : Commute a (nilLog u) := by
  rw [nilLog]
  apply Commute.sum_right
  intro i _
  exact (ha.pow_right i).smul_right _

private theorem exists_semisimple_mul_nilpotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) (hf : IsUnit f) :
    ∃ s u : Module.End ℂ V,
      Module.End.IsSemisimple s ∧ IsUnit s ∧ IsNilpotent (u - 1) ∧ Commute s u ∧ f = s * u := by
  obtain ⟨n, hn_mem, s, hs_mem, hn, hs, hf_eq⟩ := f.exists_isNilpotent_isSemisimple
  have hfn : Commute f n := Algebra.commute_of_mem_adjoin_self hn_mem
  have hfs : Commute f s := Algebra.commute_of_mem_adjoin_self hs_mem
  have hns : Commute n s :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hs_mem hfn.symm
  have hs_unit : IsUnit s := by
    have hs_eq : s = f + -n := by rw [hf_eq]; abel
    rw [hs_eq]
    exact hn.neg.isUnit_add_left_of_commute hf hfn.symm.neg_left
  let g : (Module.End ℂ V)ˣ := hf.unit
  let s' : (Module.End ℂ V)ˣ := hs_unit.unit
  let u' : (Module.End ℂ V)ˣ := s'⁻¹ * g
  have hg_val : (g : Module.End ℂ V) = f := hf.unit_spec
  have hs'_val : (s' : Module.End ℂ V) = s := hs_unit.unit_spec
  have hsg : Commute s' g := by
    apply Commute.units_of_val
    rw [hs'_val, hg_val]
    exact hfs.symm
  have hns' : Commute ((s'⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) n := by
    apply Commute.units_inv_left
    rw [hs'_val]
    exact hns.symm
  have hu'_sub : (u' : Module.End ℂ V) - 1 =
      ((s'⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) * n := by
    dsimp only [u']
    rw [Units.val_mul]
    change ((s'⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) * f - 1 = _
    rw [hf_eq, mul_add, ← hs'_val]
    simp
  have hu_nil : IsNilpotent ((u' : Module.End ℂ V) - 1) := by
    rw [hu'_sub]
    exact hns'.isNilpotent_mul_left hn
  have hsu : Commute s' u' := by
    dsimp only [u']
    exact (Commute.refl s').inv_right.mul_right hsg
  have hprod : (s' : Module.End ℂ V) * (u' : Module.End ℂ V) = f := by
    dsimp only [u']
    simp [hg_val]
  refine ⟨(s' : Module.End ℂ V), (u' : Module.End ℂ V), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs'_val]; exact hs
  · rw [hs'_val]; exact hs_unit
  · exact hu_nil
  · exact hsu.units_val
  · exact hprod.symm

private theorem exists_log_of_isUnit_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hAdet : IsUnit A.det) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, NormedSpace.exp B = A := by
  let V := Fin n → ℂ
  let f : Module.End ℂ V := Matrix.toLinAlgEquiv' A
  have hAunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hAdet
  have hfunit : IsUnit f := hAunit.map Matrix.toLinAlgEquiv'
  obtain ⟨s, u, hs, hsun, hu, hsu, hprod⟩ := exists_semisimple_mul_nilpotent f hfunit
  let S : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrixAlgEquiv' s
  let U : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrixAlgEquiv' u
  have hSsem : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' S) := by
    rw [show Matrix.toLinAlgEquiv' S = s from Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' s]
    exact hs
  have hSun : IsUnit S := hsun.map LinearMap.toMatrixAlgEquiv'
  have hUnil : IsNilpotent (U - 1) := by
    have h := hu.map LinearMap.toMatrixAlgEquiv'
    simpa only [map_sub, map_one, U] using h
  have hUS : Commute U S := (hsu.map LinearMap.toMatrixAlgEquiv').symm
  have hA_SU : A = S * U := by
    calc A = LinearMap.toMatrixAlgEquiv' f := (LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' A).symm
      _ = LinearMap.toMatrixAlgEquiv' (s * u) := by rw [hprod]
      _ = LinearMap.toMatrixAlgEquiv' s * LinearMap.toMatrixAlgEquiv' u := map_mul _ _ _
      _ = S * U := rfl
  obtain ⟨Ls, hLs_exp, hLsU⟩ := semisimple_matrix_log hSsem hSun hUS
  let Lu : Matrix (Fin n) (Fin n) ℂ := nilLog U
  have hLu_exp : NormedSpace.exp Lu = U := by
    rw [normedSpace_exp_eq_exp (isNilpotent_nilLog hUnil), nilLog_exp hUnil]
  have hcomm : Commute Ls Lu :=
    commute_nilLog (u := U) (hLsU.sub_right (Commute.one_right Ls))
  refine ⟨Ls + Lu, ?_⟩
  calc NormedSpace.exp (Ls + Lu)
      = NormedSpace.exp Ls * NormedSpace.exp Lu := Matrix.exp_add_of_commute Ls Lu hcomm
    _ = S * U := by rw [hLs_exp, hLu_exp]
    _ = A := hA_SU.symm

theorem p6_4 : p6_4_stmt := by
  intro n A
  change (∃ B : Matrix (Fin n) (Fin n) ℂ, NormedSpace.exp B = A) ↔ IsUnit A.det
  constructor
  · rintro ⟨B, rfl⟩
    exact (Matrix.isUnit_iff_isUnit_det (NormedSpace.exp B)).mp (Matrix.isUnit_exp B)
  · intro hA
    exact exists_log_of_isUnit_det A hA

end

end awesome_exams.ma111.final.y2024_spring.p6_4
