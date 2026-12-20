module

public import awesome_exams.ma103.final.y2021_fall.p4.statement
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2021_fall.p4

public section

theorem p4_a : p4_a_stmt := by
  intro K V _ _ _ _ T v _hv
  constructor
  · exact FiniteDimensional.of_injective (cyclicSubspace T v).subtype Subtype.val_injective
  · intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨n, rfl⟩
      refine Submodule.subset_span ⟨n + 1, ?_⟩
      simp [pow_succ']
    · simp [map_zero]
    · intro a b _ _ ha hb
      rw [map_add]
      exact (cyclicSubspace T v).add_mem ha hb
    · intro c a _ ha
      rw [map_smul]
      exact (cyclicSubspace T v).smul_mem c ha

theorem p4_b : p4_b_stmt := by
  intro K V _ _ _ _ T v hv
  let U := cyclicSubspace T v
  let k := Module.finrank K U
  let p : ℕ → V := fun n => (T ^ n) v
  have hpU : ∀ n : ℕ, p n ∈ U := fun n => Submodule.subset_span ⟨n, rfl⟩
  have hUdef : U = Submodule.span K (Set.range p) := rfl
  let q : Fin k → U := fun i => ⟨p (i : ℕ), hpU (i : ℕ)⟩
  have hq_li : LinearIndependent K q := by
    classical
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    let S : Finset (Fin k) := Finset.univ.filter (fun i => c i ≠ 0)
    have hSne : S.Nonempty := by
      rcases hnot with ⟨i, hi⟩
      exact ⟨i, by simp [S, hi]⟩
    let j : Fin k := S.max' hSne
    have hjS : j ∈ S := Finset.max'_mem S hSne
    have hcj : c j ≠ 0 := by
      simpa [S] using hjS
    have hmax : ∀ i : Fin k, c i ≠ 0 → i ≤ j := by
      intro i hi
      exact Finset.le_max' S i (by simp [S, hi])
    have hrelV : ∑ i : Fin k, c i • p (i : ℕ) = 0 := by
      have h := congrArg (fun x : U => (x : V)) hc
      simpa [q, map_sum, map_smul] using h
    have hsumS : ∑ i ∈ S, c i • p (i : ℕ) = 0 := by
      have hsum : ∑ i ∈ S, c i • p (i : ℕ) = ∑ i : Fin k, c i • p (i : ℕ) := by
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro i _ hi
        have hci : c i = 0 := by
          by_contra hci
          exact hi (by simp [S, hci])
        rw [hci, zero_smul]
      rw [hsum]
      exact hrelV
    have hsumS_split :
        c j • p (j : ℕ) + ∑ i ∈ S.erase j, c i • p (i : ℕ) = 0 := by
      rw [Finset.add_sum_erase S (fun i => c i • p (i : ℕ)) hjS]
      exact hsumS
    let jn : ℕ := (j : ℕ)
    let W : Submodule K V :=
      Submodule.span K (Set.range (fun i : Fin jn => p (i : ℕ)))
    have htermW : ∀ i ∈ S.erase j, c i • p (i : ℕ) ∈ W := by
      intro i hi
      have hmem := Finset.mem_erase.mp hi
      have hne : i ≠ j := hmem.1
      have hiS : i ∈ S := hmem.2
      have hci : c i ≠ 0 := by simpa [S] using hiS
      have hle : i ≤ j := hmax i hci
      have hlt : i < j := lt_of_le_of_ne hle hne
      have hival : (i : ℕ) < jn := hlt
      exact W.smul_mem (c i) (Submodule.subset_span ⟨⟨(i : ℕ), hival⟩, rfl⟩)
    have hrestW : ∑ i ∈ S.erase j, c i • p (i : ℕ) ∈ W :=
      Submodule.sum_mem W fun i hi => htermW i hi
    have hpjW : p (j : ℕ) ∈ W := by
      have hnegW : -∑ i ∈ S.erase j, c i • p (i : ℕ) ∈ W := W.neg_mem hrestW
      have hcjW : c j • p (j : ℕ) ∈ W := by
        have hneg : c j • p (j : ℕ) = -∑ i ∈ S.erase j, c i • p (i : ℕ) :=
          eq_neg_iff_add_eq_zero.mpr hsumS_split
        rw [hneg]
        exact hnegW
      have hp_eq : p (j : ℕ) = (c j)⁻¹ • (c j • p (j : ℕ)) := by
        rw [smul_smul, inv_mul_cancel₀ hcj, one_smul]
      rw [hp_eq]
      exact W.smul_mem (c j)⁻¹ hcjW
    have hjnpos : 0 < jn := by
      by_contra h
      have hzero : jn = 0 := Nat.eq_zero_of_not_pos h
      have hWbot : W = ⊥ := by simp [W, hzero]
      have hpj_zero : p (j : ℕ) = 0 := by
        have hmem : p (j : ℕ) ∈ (⊥ : Submodule K V) := by
          simpa [hWbot] using hpjW
        simpa using hmem
      apply hv
      have hjval : (j : ℕ) = 0 := hzero
      simpa [p, hjval] using hpj_zero
    have hstep : ∀ n : ℕ, p (n + 1) = T (p n) := by
      intro n
      simp [p, pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    have hTW : ∀ x ∈ W, T x ∈ W := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro y ⟨i, rfl⟩
        have hTy : T (p (i : ℕ)) = p ((i : ℕ) + 1) := (hstep (i : ℕ)).symm
        rw [hTy]
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hlt | heq
        · exact Submodule.subset_span ⟨⟨(i : ℕ) + 1, hlt⟩, rfl⟩
        · have hjeq : (i : ℕ) + 1 = (j : ℕ) := by
            have : (i : ℕ) + 1 = jn := by
              simpa [Nat.succ_eq_add_one] using heq
            simpa [jn] using this
          have : p ((i : ℕ) + 1) = p (j : ℕ) := by rw [hjeq]
          rw [this]
          exact hpjW
      · simp [map_zero]
      · intro a b _ _ ha hb
        rw [map_add]
        exact W.add_mem ha hb
      · intro a x _ hxa
        rw [map_smul]
        exact W.smul_mem a hxa
    have hbase : p 0 ∈ W := by
      simpa using Submodule.subset_span
        (Set.mem_range_self (⟨0, hjnpos⟩ : Fin jn))
    have hall : ∀ n : ℕ, p n ∈ W := by
      intro n
      induction n with
      | zero => simpa [p] using hbase
      | succ n ih =>
        rw [hstep n]
        exact hTW (p n) ih
    have hUleW : U ≤ W := by
      rw [hUdef, Submodule.span_le]
      rintro x ⟨n, rfl⟩
      exact hall n
    have hWleU : W ≤ U := by
      change Submodule.span K (Set.range (fun i : Fin jn => p (i : ℕ))) ≤ U
      rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      exact hpU (i : ℕ)
    have hUW : U = W := le_antisymm hUleW hWleU
    have hdimW : Module.finrank K W ≤ jn := by
      have hcard : Fintype.card (Set.range (fun i : Fin jn => p (i : ℕ))) ≤ jn := by
        simpa using Fintype.card_range_le (fun i : Fin jn => p (i : ℕ))
      calc
        Module.finrank K W
            = Module.finrank K (Submodule.span K
                (Set.range (fun i : Fin jn => p (i : ℕ)))) := rfl
        _ ≤ (Set.range (fun i : Fin jn => p (i : ℕ))).toFinset.card :=
              finrank_span_le_card _
        _ = Fintype.card (Set.range (fun i : Fin jn => p (i : ℕ))) :=
              Set.toFinset_card _
        _ ≤ jn := hcard
    have hdimle : Module.finrank K U ≤ jn := by
      rw [hUW]
      exact hdimW
    have hlt : jn < k := j.isLt
    omega
  have hspanq_top : Submodule.span K (Set.range q) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hcard :=
      (linearIndependent_iff_card_eq_finrank_span (R := K) (M := U) (b := q)).mp hq_li
    have hk : Fintype.card (Fin k) = Module.finrank K U := by simp [k]
    rw [hk] at hcard
    simpa [Set.finrank] using hcard.symm
  refine ⟨Module.Basis.mk hq_li (by rw [hspanq_top]), ?_⟩
  intro i
  simp [Module.Basis.coe_mk, q, p]

theorem p4_c : p4_c_stmt := by
  intro K V _ _ _ _ T v hv hU a hrel
  let U := cyclicSubspace T v
  let k := Module.finrank K U
  let A : Module.End K U := restrictTo T U hU
  obtain ⟨b, hb⟩ := p4_b T v hv
  have hUne : U ≠ ⊥ := by
    intro hbot
    have hvmem : v ∈ U := by
      have h0 : (T ^ 0) v = v := by simp
      have hsub : (T ^ 0) v ∈ U := Submodule.subset_span (Set.mem_range_self (0 : ℕ))
      rwa [h0] at hsub
    have : v ∈ (⊥ : Submodule K V) := by simpa [hbot] using hvmem
    exact hv (by simpa using this)
  have hkpos : 0 < k := by
    have h1 : 1 ≤ k := Submodule.one_le_finrank_iff.mpr hUne
    exact h1
  let i0 : Fin k := ⟨0, hkpos⟩
  have hAi : ∀ n : ℕ, ((A ^ n) (b i0) : V) = (T ^ n) v := by
    intro n
    have hpow : A ^ n = (T ^ n).restrict
        (Module.End.pow_apply_mem_of_forall_mem (f' := T) n hU) := by
      simpa [A, restrictTo] using Module.End.pow_restrict (f' := T) (p := U) n hU
    rw [hpow, LinearMap.coe_restrict_apply]
    have hb0 : ((b i0 : U) : V) = v := by simpa [i0] using hb i0
    rw [hb0]
  let Ppoly : Polynomial K :=
    Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)
  have hPmonic : Ppoly.Monic := by
    simp only [Ppoly]
    exact Polynomial.monic_X_pow_add (by simpa using Polynomial.degree_sum_fin_lt a)
  have hPdeg : Ppoly.degree = (k : WithBot ℕ) := by
    simp only [Ppoly]
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · rw [Polynomial.degree_X_pow]
    · simpa [Polynomial.degree_X_pow] using Polynomial.degree_sum_fin_lt a
  have hPaeval_formula :
      Polynomial.aeval A Ppoly =
        A ^ k + ∑ i : Fin k, a i • A ^ (i : ℕ) := by
    simp only [Ppoly, map_add, map_sum, Polynomial.aeval_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow]
    congr 1
  have h_eval_i0 : (Polynomial.aeval A Ppoly) (b i0) = 0 := by
    apply Subtype.ext
    calc
      (((Polynomial.aeval A Ppoly) (b i0) : U) : V)
          = ((A ^ k) (b i0) : V) +
              ∑ i : Fin k, a i • ((A ^ (i : ℕ)) (b i0) : V) := by
            rw [hPaeval_formula]
            simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
              Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul]
      _ = (T ^ k) v + ∑ i : Fin k, a i • (T ^ (i : ℕ)) v := by
            simp only [hAi]
      _ = 0 := by
            rw [add_comm]
            exact hrel
  have hcomm : Commute (Polynomial.aeval A Ppoly) A := by
    have h1 : Polynomial.aeval A Ppoly * A =
        Polynomial.aeval A (Ppoly * Polynomial.X) := by
      rw [Polynomial.aeval_mul, Polynomial.aeval_X]
    have h2 : A * Polynomial.aeval A Ppoly =
        Polynomial.aeval A (Polynomial.X * Ppoly) := by
      rw [Polynomial.aeval_mul, Polynomial.aeval_X]
    rw [commute_iff_eq, h1, h2, mul_comm]
  have hbi : ∀ i : Fin k, b i = (A ^ (i : ℕ)) (b i0) := by
    intro i
    apply Subtype.ext
    exact (hb i).trans (hAi (i : ℕ)).symm
  have hvanish : ∀ i : Fin k, (Polynomial.aeval A Ppoly) (b i) = 0 := by
    intro i
    rw [hbi i]
    calc
      (Polynomial.aeval A Ppoly) ((A ^ (i : ℕ)) (b i0))
          = ((Polynomial.aeval A Ppoly) * A ^ (i : ℕ)) (b i0) := by
              rw [mul_apply_eq_comp]
      _ = (A ^ (i : ℕ) * Polynomial.aeval A Ppoly) (b i0) := by
              rw [(hcomm.pow_right (i : ℕ)).eq]
      _ = (A ^ (i : ℕ)) ((Polynomial.aeval A Ppoly) (b i0)) := by
              rw [mul_apply_eq_comp]
      _ = 0 := by
              rw [h_eval_i0, map_zero]
  have hPzero : Polynomial.aeval A Ppoly = 0 := by
    refine Module.Basis.ext b fun i => ?_
    simpa using hvanish i
  have hliA : LinearIndependent K (fun i : Fin k => A ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum_b : ∑ j : Fin k, c j • b j = 0 := by
      have h := congrArg (fun f : Module.End K U => f (b i0)) hc
      have h1 : (∑ j : Fin k, c j • A ^ (j : ℕ)) (b i0) =
          ∑ j : Fin k, c j • b j := by
        rw [LinearMap.sum_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [LinearMap.smul_apply]
        congr 1
        exact (hbi j).symm
      rw [h1] at h
      simpa using h
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c hsum_b i
  have hminpoly : minpoly K A = Ppoly :=
    minpoly.eq_of_linearIndependent K A hPmonic hPzero k hPdeg hliA
  have hchar : A.charpoly = Ppoly := by
    have hmin_dvd : minpoly K A ∣ A.charpoly := LinearMap.minpoly_dvd_charpoly A
    have hchar_monic : A.charpoly.Monic := LinearMap.charpoly_monic A
    have hmin_monic : (minpoly K A).Monic := minpoly.monic (LinearMap.isIntegral A)
    have hdeg : A.charpoly.natDegree ≤ (minpoly K A).natDegree := by
      rw [LinearMap.charpoly_natDegree, hminpoly,
        Polynomial.natDegree_eq_of_degree_eq_some hPdeg]
    have hEq : A.charpoly = minpoly K A :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmin_monic hchar_monic hmin_dvd hdeg
    rw [hEq, hminpoly]
  change examCharpoly A = cyclicPoly k a
  rw [examCharpoly, cyclicPoly, hchar]

theorem p4_d : p4_d_stmt := by
  intro K V _ _ _ _ T
  rw [examCharpoly, Polynomial.aeval_mul, LinearMap.aeval_self_charpoly, mul_zero]

theorem p4 : p4_stmt := ⟨p4_a, p4_b, p4_c, p4_d⟩

end

end awesome_exams.ma103.final.y2021_fall.p4
