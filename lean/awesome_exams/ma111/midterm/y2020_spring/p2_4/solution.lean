module

public import awesome_exams.ma111.midterm.y2020_spring.p2_4.statement
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

open Polynomial Module

namespace awesome_exams.ma111.midterm.y2020_spring.p2_4

public section

section EndHelpers

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ### Conjugation algebra helpers -/

private lemma conj_add_smul_one (e : V ≃ₗ[ℂ] V) (f : Module.End ℂ V) (a : ℂ) :
    e.conj (a • 1 + f) = a • 1 + e.conj f := by
  change (LinearEquiv.conjAlgEquiv ℂ e) (a • 1 + f)
    = a • 1 + (LinearEquiv.conjAlgEquiv ℂ e) f
  rw [map_add, map_smul, map_one]

private lemma conj_one_eq_one (e : V ≃ₗ[ℂ] V) : e.conj (1 : Module.End ℂ V) = 1 := by
  change (LinearEquiv.conjAlgEquiv ℂ e) 1 = 1
  rw [map_one]

private lemma conj_pow (e : V ≃ₗ[ℂ] V) (f : Module.End ℂ V) (n : ℕ) :
    e.conj (f ^ n) = (e.conj f) ^ n := by
  change (LinearEquiv.conjAlgEquiv ℂ e) (f ^ n) = ((LinearEquiv.conjAlgEquiv ℂ e) f) ^ n
  rw [map_pow]

private lemma conj_zero (e : V ≃ₗ[ℂ] V) : e.conj (0 : Module.End ℂ V) = 0 := by
  change (LinearEquiv.conjAlgEquiv ℂ e) 0 = 0
  rw [map_zero]

private lemma conj_trans_apply (e₁ e₂ : V ≃ₗ[ℂ] V) (f : Module.End ℂ V) :
    (e₁.trans e₂).conj f = e₂.conj (e₁.conj f) := by
  rw [← LinearEquiv.conj_trans]
  rfl

/-! ### Prod decomposition gluing -/

private lemma prodEquiv_conj_prodMap {W₁ W₂ : Submodule ℂ V} (h : IsCompl W₁ W₂)
    (f : Module.End ℂ V) (hf₁ : ∀ x ∈ W₁, f x ∈ W₁) (hf₂ : ∀ x ∈ W₂, f x ∈ W₂) :
    (Submodule.prodEquivOfIsCompl W₁ W₂ h).conj
      ((f.restrict hf₁).prodMap (f.restrict hf₂)) = f := by
  apply LinearMap.ext
  intro x
  rw [LinearEquiv.conj_apply_apply]
  let φ := Submodule.prodEquivOfIsCompl W₁ W₂ h
  let p : W₁ := (φ.symm x).1
  let q : W₂ := (φ.symm x).2
  have hpq : (p : V) + (q : V) = x := by
    have hx : φ (p, q) = x := by
      have h := φ.apply_symm_apply x
      rwa [show φ.symm x = (p, q) from rfl] at h
    rw [Submodule.coe_prodEquivOfIsCompl'] at hx
    exact hx
  have hcomp : φ ((f.restrict hf₁).prodMap (f.restrict hf₂) (p, q))
      = (f.restrict hf₁ p : V) + (f.restrict hf₂ q : V) := by
    rw [LinearMap.prodMap_apply]
    exact Submodule.coe_prodEquivOfIsCompl' W₁ W₂ h _
  rw [show (φ.symm x) = (p, q) from rfl]
  rw [hcomp]
  have hp : ((f.restrict hf₁ p : W₁) : V) = f (p : V) := by
    rw [LinearMap.restrict_apply]
  have hq : ((f.restrict hf₂ q : W₂) : V) = f (q : V) := by
    rw [LinearMap.restrict_apply]
  rw [hp, hq, ← map_add, hpq]

private lemma conj_of_isCompl {W₁ W₂ W₁' W₂' : Submodule ℂ V}
    (h : IsCompl W₁ W₂) (h' : IsCompl W₁' W₂')
    (f g : Module.End ℂ V)
    (hf₁ : ∀ x ∈ W₁, f x ∈ W₁) (hf₂ : ∀ x ∈ W₂, f x ∈ W₂)
    (hg₁ : ∀ x ∈ W₁', g x ∈ W₁') (hg₂ : ∀ x ∈ W₂', g x ∈ W₂')
    (e₁ : W₁ ≃ₗ[ℂ] W₁') (e₂ : W₂ ≃ₗ[ℂ] W₂')
    (he₁ : e₁.conj (f.restrict hf₁) = g.restrict hg₁)
    (he₂ : e₂.conj (f.restrict hf₂) = g.restrict hg₂) :
    ∃ e : V ≃ₗ[ℂ] V, e.conj f = g := by
  let φ := Submodule.prodEquivOfIsCompl W₁ W₂ h
  let φ' := Submodule.prodEquivOfIsCompl W₁' W₂' h'
  let F := (f.restrict hf₁).prodMap (f.restrict hf₂)
  let G := (g.restrict hg₁).prodMap (g.restrict hg₂)
  have hF : φ.conj F = f := prodEquiv_conj_prodMap h f hf₁ hf₂
  have hG : φ'.conj G = g := prodEquiv_conj_prodMap h' g hg₁ hg₂
  have hE : (e₁.prodCongr e₂).conj F = G := by
    apply LinearMap.ext
    rintro ⟨p, q⟩
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply]
    have hp : e₁ ((f.restrict hf₁) (e₁.symm p)) = (g.restrict hg₁) p := by
      have := congrArg (fun T : Module.End ℂ W₁' => T p) he₁
      simpa [LinearEquiv.conj_apply_apply] using this
    have hq : e₂ ((f.restrict hf₂) (e₂.symm q)) = (g.restrict hg₂) q := by
      have := congrArg (fun T : Module.End ℂ W₂' => T q) he₂
      simpa [LinearEquiv.conj_apply_apply] using this
    change (e₁ ((f.restrict hf₁) (e₁.symm p)), e₂ ((f.restrict hf₂) (e₂.symm q)))
      = ((g.restrict hg₁) p, (g.restrict hg₂) q)
    rw [hp, hq]
  have hF' : φ.symm.conj f = F := by
    rw [← hF, LinearEquiv.conj_symm_conj]
  refine ⟨φ.symm.trans ((e₁.prodCongr e₂).trans φ'), ?_⟩
  calc
    (φ.symm.trans ((e₁.prodCongr e₂).trans φ')).conj f
        = φ'.conj ((e₁.prodCongr e₂).conj (φ.symm.conj f)) := by
            rw [← LinearEquiv.conj_trans, ← LinearEquiv.conj_trans]
            simp only [LinearEquiv.trans_apply]
    _ = φ'.conj ((e₁.prodCongr e₂).conj F) := by rw [hF']
    _ = φ'.conj G := by rw [hE]
    _ = g := hG

end EndHelpers

section PolyFacts

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private lemma aeval_X_sub_C (f : Module.End ℂ V) (a : ℂ) :
    aeval f (X - C a) = f - a • (1 : Module.End ℂ V) := by
  simp [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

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

/-! ### Scalar restriction conjugacy -/

private lemma conj_restrict_of_smul {W W' : Submodule ℂ V}
    (f g : Module.End ℂ V) (hf : ∀ x ∈ W, f x ∈ W) (hg : ∀ x ∈ W', g x ∈ W')
    (a : ℂ) (hfa : ∀ x : W, f x = a • (x : V)) (hga : ∀ x : W', g x = a • (x : V))
    (e : W ≃ₗ[ℂ] W') :
    e.conj (f.restrict hf) = g.restrict hg := by
  apply LinearMap.ext
  intro x
  rw [LinearEquiv.conj_apply_apply]
  apply Subtype.ext
  have h1 : ((f.restrict hf) (e.symm x) : W) = a • e.symm x := by
    apply Subtype.ext
    rw [LinearMap.restrict_apply]
    exact hfa (e.symm x)
  rw [h1]
  rw [map_smul]
  rw [LinearEquiv.apply_symm_apply]
  rw [LinearMap.restrict_apply]
  exact (hga x).symm

/-! ### Basis action conjugacy -/

private lemma conj_of_basis_action {ι : Type*} [Fintype ι]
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

end PolyFacts

section Nilpotent

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private lemma finrank_ker_eq_two_of_sq_zero (hdim : finrank ℂ V = 3) (N : Module.End ℂ V)
    (hN2 : N ^ 2 = 0) (hN : N ≠ 0) : finrank ℂ (LinearMap.ker N) = 2 := by
  have hrange_le : LinearMap.range N ≤ LinearMap.ker N := by
    rw [LinearMap.range_le_ker_iff]
    rw [← Module.End.mul_eq_comp]
    simpa [pow_two] using hN2
  have hle : finrank ℂ (LinearMap.range N) ≤ finrank ℂ (LinearMap.ker N) :=
    Submodule.finrank_mono hrange_le
  have hadd : finrank ℂ (LinearMap.range N) + finrank ℂ (LinearMap.ker N) = 3 := by
    rw [LinearMap.finrank_range_add_finrank_ker, hdim]
  have hpos : 0 < finrank ℂ (LinearMap.range N) := by
    rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
    intro hbot
    exact hN (LinearMap.range_eq_bot.mp hbot)
  omega

private lemma nilpotent_conj_dim2_sq_zero (hdim : finrank ℂ V = 2) (N N' : Module.End ℂ V)
    (hN2 : N ^ 2 = 0) (hN : N ≠ 0) (hN'2 : N' ^ 2 = 0) (hN' : N' ≠ 0) :
    ∃ e : V ≃ₗ[ℂ] V, e.conj N = N' := by
  obtain ⟨v, hv⟩ : ∃ v, N v ≠ 0 := by
    by_contra h
    push Not at h
    exact hN (LinearMap.ext h)
  obtain ⟨v', hv'⟩ : ∃ v', N' v' ≠ 0 := by
    by_contra h
    push Not at h
    exact hN' (LinearMap.ext h)
  have hNv : N (N v) = 0 := by
    have := congrArg (fun T : Module.End ℂ V => T v) hN2
    simpa [pow_two, mul_apply_eq_comp] using this
  have hN'v' : N' (N' v') = 0 := by
    have := congrArg (fun T : Module.End ℂ V => T v') hN'2
    simpa [pow_two, mul_apply_eq_comp] using this
  have hli : LinearIndependent ℂ ![N v, v] := by
    rw [show ![N v, v] = Fin.snoc ![N v] v from by simp]
    rw [linearIndependent_finSnoc]
    constructor
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg0 : g 0 • N v = 0 := by simpa using hg
      intro i
      fin_cases i
      rcases smul_eq_zero.mp hg0 with h | h
      · exact h
      · exact absurd h hv
    · intro hmem
      have hmem' : v ∈ Submodule.span ℂ {N v} := by simpa using hmem
      rw [Submodule.mem_span_singleton] at hmem'
      obtain ⟨c, hc⟩ := hmem'
      have := congrArg N hc
      simp [hNv] at this
      exact hv this.symm
  have hli' : LinearIndependent ℂ ![N' v', v'] := by
    rw [show ![N' v', v'] = Fin.snoc ![N' v'] v' from by simp]
    rw [linearIndependent_finSnoc]
    constructor
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg0 : g 0 • N' v' = 0 := by simpa using hg
      intro i
      fin_cases i
      rcases smul_eq_zero.mp hg0 with h | h
      · exact h
      · exact absurd h hv'
    · intro hmem
      have hmem' : v' ∈ Submodule.span ℂ {N' v'} := by simpa using hmem
      rw [Submodule.mem_span_singleton] at hmem'
      obtain ⟨c, hc⟩ := hmem'
      have := congrArg N' hc
      simp [hN'v'] at this
      exact hv' this.symm
  let bf : Basis (Fin 2) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
  let bg : Basis (Fin 2) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank hli' (by rw [Fintype.card_fin, hdim])
  have hbf : ⇑bf = ![N v, v] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  have hbg : ⇑bg = ![N' v', v'] := coe_basisOfLinearIndependentOfCardEqFinrank hli' _
  refine ⟨bf.equiv bg (Equiv.refl (Fin 2)), ?_⟩
  apply conj_of_basis_action bf bg N N' !![0, 1; 0, 0]
  · intro j
    fin_cases j <;> simp [hbf, hNv]
  · intro j
    fin_cases j <;> simp [hbg, hN'v']

private lemma nilpotent_conj_dim3_sq_zero (hdim : finrank ℂ V = 3) (N N' : Module.End ℂ V)
    (hN2 : N ^ 2 = 0) (hN : N ≠ 0) (hN'2 : N' ^ 2 = 0) (hN' : N' ≠ 0) :
    ∃ e : V ≃ₗ[ℂ] V, e.conj N = N' := by
  obtain ⟨v, hv⟩ : ∃ v, N v ≠ 0 := by
    by_contra h
    push Not at h
    exact hN (LinearMap.ext h)
  obtain ⟨v', hv'⟩ : ∃ v', N' v' ≠ 0 := by
    by_contra h
    push Not at h
    exact hN' (LinearMap.ext h)
  have hNv : N (N v) = 0 := by
    have := congrArg (fun T : Module.End ℂ V => T v) hN2
    simpa [pow_two, mul_apply_eq_comp] using this
  have hN'v' : N' (N' v') = 0 := by
    have := congrArg (fun T : Module.End ℂ V => T v') hN'2
    simpa [pow_two, mul_apply_eq_comp] using this
  have hker2 : finrank ℂ (LinearMap.ker N) = 2 := finrank_ker_eq_two_of_sq_zero hdim N hN2 hN
  have hker2' : finrank ℂ (LinearMap.ker N') = 2 := finrank_ker_eq_two_of_sq_zero hdim N' hN'2 hN'
  have hnotle : ¬ (LinearMap.ker N ≤ Submodule.span ℂ {N v}) := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    have h2 : finrank ℂ (Submodule.span ℂ {N v}) = 1 := by
      simpa using finrank_span_singleton (K := ℂ) hv
    rw [hker2, h2] at h1
    omega
  have hex : ∃ w, w ∈ LinearMap.ker N ∧ w ∉ Submodule.span ℂ {N v} := by
    by_contra h
    push Not at h
    exact hnotle (fun x hx => h x hx)
  obtain ⟨w, hwker, hwspan⟩ := hex
  have hw0 : N w = 0 := by simpa [LinearMap.mem_ker] using hwker
  have hnotle' : ¬ (LinearMap.ker N' ≤ Submodule.span ℂ {N' v'}) := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    have h2 : finrank ℂ (Submodule.span ℂ {N' v'}) = 1 := by
      simpa using finrank_span_singleton (K := ℂ) hv'
    rw [hker2', h2] at h1
    omega
  have hex' : ∃ w', w' ∈ LinearMap.ker N' ∧ w' ∉ Submodule.span ℂ {N' v'} := by
    by_contra h
    push Not at h
    exact hnotle' (fun x hx => h x hx)
  obtain ⟨w', hw'ker, hw'span⟩ := hex'
  have hw'0 : N' w' = 0 := by simpa [LinearMap.mem_ker] using hw'ker
  have hli2 : LinearIndependent ℂ ![N v, w] := by
    rw [show ![N v, w] = Fin.snoc ![N v] w from by simp]
    rw [linearIndependent_finSnoc]
    constructor
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg0 : g 0 • N v = 0 := by simpa using hg
      intro i
      fin_cases i
      rcases smul_eq_zero.mp hg0 with h | h
      · exact h
      · exact absurd h hv
    · simpa using hwspan
  have hli3 : LinearIndependent ℂ ![N v, w, v] := by
    rw [show ![N v, w, v] = Fin.snoc ![N v, w] v from by simp]
    rw [linearIndependent_finSnoc]
    refine ⟨hli2, ?_⟩
    intro hvspan
    have hvspan' : v ∈ Submodule.span ℂ {w, N v} := by simpa using hvspan
    rw [Submodule.mem_span_pair] at hvspan'
    obtain ⟨a, b, hab⟩ := hvspan'
    have := congrArg N hab
    simp [map_add, map_smul, hNv, hw0] at this
    exact hv this.symm
  have hli2' : LinearIndependent ℂ ![N' v', w'] := by
    rw [show ![N' v', w'] = Fin.snoc ![N' v'] w' from by simp]
    rw [linearIndependent_finSnoc]
    constructor
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg0 : g 0 • N' v' = 0 := by simpa using hg
      intro i
      fin_cases i
      rcases smul_eq_zero.mp hg0 with h | h
      · exact h
      · exact absurd h hv'
    · simpa using hw'span
  have hli3' : LinearIndependent ℂ ![N' v', w', v'] := by
    rw [show ![N' v', w', v'] = Fin.snoc ![N' v', w'] v' from by simp]
    rw [linearIndependent_finSnoc]
    refine ⟨hli2', ?_⟩
    intro hvspan
    have hvspan' : v' ∈ Submodule.span ℂ {w', N' v'} := by simpa using hvspan
    rw [Submodule.mem_span_pair] at hvspan'
    obtain ⟨a, b, hab⟩ := hvspan'
    have := congrArg N' hab
    simp [map_add, map_smul, hN'v', hw'0] at this
    exact hv' this.symm
  let bf : Basis (Fin 3) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank hli3 (by rw [Fintype.card_fin, hdim])
  let bg : Basis (Fin 3) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank hli3' (by rw [Fintype.card_fin, hdim])
  have hbf : ⇑bf = ![N v, w, v] := coe_basisOfLinearIndependentOfCardEqFinrank hli3 _
  have hbg : ⇑bg = ![N' v', w', v'] := coe_basisOfLinearIndependentOfCardEqFinrank hli3' _
  refine ⟨bf.equiv bg (Equiv.refl (Fin 3)), ?_⟩
  apply conj_of_basis_action bf bg N N' !![0, 0, 1; 0, 0, 0; 0, 0, 0]
  · intro j
    fin_cases j <;> simp [hbf, hNv, hw0, Fin.sum_univ_three]
  · intro j
    fin_cases j <;> simp [hbg, hN'v', hw'0, Fin.sum_univ_three]

set_option linter.flexible false in
private lemma nilpotent_conj_dim3_cube_zero (hdim : finrank ℂ V = 3) (N N' : Module.End ℂ V)
    (hN3 : N ^ 3 = 0) (hN2 : N ^ 2 ≠ 0) (hN'3 : N' ^ 3 = 0) (hN'2 : N' ^ 2 ≠ 0) :
    ∃ e : V ≃ₗ[ℂ] V, e.conj N = N' := by
  obtain ⟨v, hv⟩ : ∃ v, N (N v) ≠ 0 := by
    by_contra h
    push Not at h
    apply hN2
    apply LinearMap.ext
    intro x
    simpa [pow_two, mul_apply_eq_comp] using h x
  obtain ⟨v', hv'⟩ : ∃ v', N' (N' v') ≠ 0 := by
    by_contra h
    push Not at h
    apply hN'2
    apply LinearMap.ext
    intro x
    simpa [pow_two, mul_apply_eq_comp] using h x
  have hN3v : N (N (N v)) = 0 := by
    have := congrArg (fun T : Module.End ℂ V => T v) hN3
    simpa [pow_succ, mul_apply_eq_comp] using this
  have hN'3v' : N' (N' (N' v')) = 0 := by
    have := congrArg (fun T : Module.End ℂ V => T v') hN'3
    simpa [pow_succ, mul_apply_eq_comp] using this
  have hli : LinearIndependent ℂ ![N (N v), N v, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • N (N v) + g 1 • N v + g 2 • v = 0 := by
      simpa [Fin.sum_univ_three] using hg
    have hN2sum := congrArg (fun x => N (N x)) hsum
    simp [map_add, map_smul, hN3v] at hN2sum
    have hg2 : g 2 = 0 := by
      rcases hN2sum with h | h
      · exact h
      · exact absurd h hv
    -- apply N to hsum after g2 = 0
    have hNsum := congrArg N hsum
    simp [map_add, map_smul, hN3v, hg2] at hNsum
    have hg1 : g 1 = 0 := by
      rcases hNsum with h | h
      · exact h
      · exact absurd h hv
    have hg0 : g 0 = 0 := by
      have : g 0 • N (N v) = 0 := by
        rw [hg1, hg2] at hsum
        simpa using hsum
      rcases smul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hv
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  have hli' : LinearIndependent ℂ ![N' (N' v'), N' v', v'] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • N' (N' v') + g 1 • N' v' + g 2 • v' = 0 := by
      simpa [Fin.sum_univ_three] using hg
    have hN2sum := congrArg (fun x => N' (N' x)) hsum
    simp [map_add, map_smul, hN'3v'] at hN2sum
    have hg2 : g 2 = 0 := by
      rcases hN2sum with h | h
      · exact h
      · exact absurd h hv'
    have hNsum := congrArg N' hsum
    simp [map_add, map_smul, hN'3v', hg2] at hNsum
    have hg1 : g 1 = 0 := by
      rcases hNsum with h | h
      · exact h
      · exact absurd h hv'
    have hg0 : g 0 = 0 := by
      have : g 0 • N' (N' v') = 0 := by
        rw [hg1, hg2] at hsum
        simpa using hsum
      rcases smul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hv'
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  let bf : Basis (Fin 3) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
  let bg : Basis (Fin 3) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank hli' (by rw [Fintype.card_fin, hdim])
  have hbf : ⇑bf = ![N (N v), N v, v] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  have hbg : ⇑bg = ![N' (N' v'), N' v', v'] := coe_basisOfLinearIndependentOfCardEqFinrank hli' _
  refine ⟨bf.equiv bg (Equiv.refl (Fin 3)), ?_⟩
  apply conj_of_basis_action bf bg N N' !![0, 1, 0; 0, 0, 1; 0, 0, 0]
  · intro j
    fin_cases j <;> simp [hbf, hN3v, Fin.sum_univ_three]
  · intro j
    fin_cases j <;> simp [hbg, hN'3v', Fin.sum_univ_three]

end Nilpotent

section RootCases

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private lemma mul_sub_smul_eq_zero_of_aeval (f : Module.End ℂ V) (a b : ℂ)
    (h : aeval f ((X - C a) * (X - C b)) = 0) :
    (f - a • 1) * (f - b • 1) = 0 := by
  rw [map_mul, aeval_X_sub_C, aeval_X_sub_C] at h
  exact h

private lemma apply_eq_smul_of_mem_ker (f : Module.End ℂ V) (a : ℂ) {x : V}
    (hx : x ∈ LinearMap.ker (f - a • 1)) : f x = a • x := by
  have h : (f - a • 1) x = 0 := by simpa [LinearMap.mem_ker] using hx
  have h' : f x - a • x = 0 := by simpa using h
  exact sub_eq_zero.mp h'

private lemma maxGenEigenspace_eq_ker_of_mul_eq_zero (f : Module.End ℂ V) {a b : ℂ} (hab : a ≠ b)
    (h : (f - a • 1) * (f - b • 1) = 0) :
    f.maxGenEigenspace a = LinearMap.ker (f - a • 1) := by
  have hcop : IsCoprime (X - C a : ℂ[X]) (X - C b) :=
    isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
  have hcompl : IsCompl (LinearMap.ker (f - a • 1)) (LinearMap.ker (f - b • 1)) := by
    have h0 := isCompl_ker_aeval_of_isCoprime f hcop (p := X - C a) (q := X - C b)
      (by rw [map_mul, aeval_X_sub_C, aeval_X_sub_C]; exact h)
    rwa [aeval_X_sub_C, aeval_X_sub_C] at h0
  apply le_antisymm
  · intro x hx
    rw [Module.End.mem_maxGenEigenspace] at hx
    obtain ⟨k, hk⟩ := hx
    have hxsup : x ∈ LinearMap.ker (f - a • 1) ⊔ LinearMap.ker (f - b • 1) := by
      rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨xa, hxa, xb, hxb, hxab⟩ := Submodule.mem_sup.mp hxsup
    have hk' : ((f - a • 1) ^ k) (xa + xb) = 0 := by
      rw [← hxab] at hk
      exact hk
    have hxa_act : (f - a • 1) xa = 0 := by simpa [LinearMap.mem_ker] using hxa
    have hxb_f : f xb = b • xb := apply_eq_smul_of_mem_ker f b hxb
    rw [LinearMap.mem_ker]
    rw [← hxab]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have h0 : xa + xb = 0 := by simpa [hk0] using hk'
      rw [h0, map_zero]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have hxb_act2 : (f - a • 1) xb = (b - a) • xb := by
        have h1 : (f - a • 1) xb = f xb - a • xb := by simp
        rw [h1, hxb_f, ← sub_smul]
      have hpow : ∀ n : ℕ, ((f - a • 1) ^ n) xb = (b - a) ^ n • xb := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [pow_succ, mul_apply_eq_comp, hxb_act2, map_smul, ih, smul_smul, ← pow_succ']
      have hcalc : (b - a) ^ (m + 1) • xb = 0 := by
        have h := hk'
        rw [pow_succ, mul_apply_eq_comp, map_add, hxa_act, zero_add, hxb_act2, map_smul, hpow,
          smul_smul, ← pow_succ'] at h
        exact h
      have hxbt : xb = 0 := by
        rcases smul_eq_zero.mp hcalc with hc | hc
        · exact absurd hc (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hab)))
        · exact hc
      rw [hxbt, add_zero]
      exact hxa_act
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨1, by simpa using hx⟩

private lemma finrank_ker_eq_rootMultiplicity (f : Module.End ℂ V) {a b : ℂ} (hab : a ≠ b)
    (h : (f - a • 1) * (f - b • 1) = 0) :
    finrank ℂ (LinearMap.ker (f - a • 1)) = f.charpoly.rootMultiplicity a := by
  rw [← maxGenEigenspace_eq_ker_of_mul_eq_zero f hab h]
  exact LinearMap.finrank_maxGenEigenspace_eq f a

private lemma conj_two_roots_squarefree (hdim : finrank ℂ V = 3) (f g : Module.End ℂ V)
    (a b : ℂ) (hab : a ≠ b)
    (hfm : aeval f ((X - C a) * (X - C b)) = 0)
    (hgm : aeval g ((X - C a) * (X - C b)) = 0)
    (hp : f.charpoly = g.charpoly) :
    ∃ e : V ≃ₗ[ℂ] V, e.conj f = g := by
  have hfmul : (f - a • 1) * (f - b • 1) = 0 := mul_sub_smul_eq_zero_of_aeval f a b hfm
  have hgmul : (g - a • 1) * (g - b • 1) = 0 := mul_sub_smul_eq_zero_of_aeval g a b hgm
  have hfm' : aeval f ((X - C b) * (X - C a)) = 0 := by
    rw [mul_comm (X - C b) (X - C a)]; exact hfm
  have hgm' : aeval g ((X - C b) * (X - C a)) = 0 := by
    rw [mul_comm (X - C b) (X - C a)]; exact hgm
  have hfmul' : (f - b • 1) * (f - a • 1) = 0 := mul_sub_smul_eq_zero_of_aeval f b a hfm'
  have hgmul' : (g - b • 1) * (g - a • 1) = 0 := mul_sub_smul_eq_zero_of_aeval g b a hgm'
  have hcop : IsCoprime (X - C a : ℂ[X]) (X - C b) :=
    isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
  have hcomplf : IsCompl (LinearMap.ker (f - a • 1)) (LinearMap.ker (f - b • 1)) := by
    have h0 := isCompl_ker_aeval_of_isCoprime f hcop (p := X - C a) (q := X - C b)
      (by rw [map_mul, aeval_X_sub_C, aeval_X_sub_C]; exact hfmul)
    rwa [aeval_X_sub_C, aeval_X_sub_C] at h0
  have hcomplg : IsCompl (LinearMap.ker (g - a • 1)) (LinearMap.ker (g - b • 1)) := by
    have h0 := isCompl_ker_aeval_of_isCoprime g hcop (p := X - C a) (q := X - C b)
      (by rw [map_mul, aeval_X_sub_C, aeval_X_sub_C]; exact hgmul)
    rwa [aeval_X_sub_C, aeval_X_sub_C] at h0
  have hfainv : ∀ x ∈ LinearMap.ker (f - a • 1), f x ∈ LinearMap.ker (f - a • 1) := by
    have h0 := mapsTo_ker_aeval f (X - C a)
    rwa [aeval_X_sub_C] at h0
  have hfbinv : ∀ x ∈ LinearMap.ker (f - b • 1), f x ∈ LinearMap.ker (f - b • 1) := by
    have h0 := mapsTo_ker_aeval f (X - C b)
    rwa [aeval_X_sub_C] at h0
  have hgainv : ∀ x ∈ LinearMap.ker (g - a • 1), g x ∈ LinearMap.ker (g - a • 1) := by
    have h0 := mapsTo_ker_aeval g (X - C a)
    rwa [aeval_X_sub_C] at h0
  have hgbinv : ∀ x ∈ LinearMap.ker (g - b • 1), g x ∈ LinearMap.ker (g - b • 1) := by
    have h0 := mapsTo_ker_aeval g (X - C b)
    rwa [aeval_X_sub_C] at h0
  have hfa : finrank ℂ (LinearMap.ker (f - a • 1)) = f.charpoly.rootMultiplicity a :=
    finrank_ker_eq_rootMultiplicity f hab hfmul
  have hfb : finrank ℂ (LinearMap.ker (f - b • 1)) = f.charpoly.rootMultiplicity b :=
    finrank_ker_eq_rootMultiplicity f (Ne.symm hab) hfmul'
  have hga : finrank ℂ (LinearMap.ker (g - a • 1)) = g.charpoly.rootMultiplicity a :=
    finrank_ker_eq_rootMultiplicity g hab hgmul
  have hgb : finrank ℂ (LinearMap.ker (g - b • 1)) = g.charpoly.rootMultiplicity b :=
    finrank_ker_eq_rootMultiplicity g (Ne.symm hab) hgmul'
  have hdimeqa : finrank ℂ (LinearMap.ker (f - a • 1)) = finrank ℂ (LinearMap.ker (g - a • 1)) := by
    rw [hfa, hga, hp]
  have hdimeqb : finrank ℂ (LinearMap.ker (f - b • 1)) = finrank ℂ (LinearMap.ker (g - b • 1)) := by
    rw [hfb, hgb, hp]
  let ea : LinearMap.ker (f - a • 1) ≃ₗ[ℂ] LinearMap.ker (g - a • 1) :=
    LinearEquiv.ofFinrankEq _ _ hdimeqa
  let eb : LinearMap.ker (f - b • 1) ≃ₗ[ℂ] LinearMap.ker (g - b • 1) :=
    LinearEquiv.ofFinrankEq _ _ hdimeqb
  have hea : ea.conj (f.restrict hfainv) = g.restrict hgainv :=
    conj_restrict_of_smul (W := LinearMap.ker (f - a • 1))
      (W' := LinearMap.ker (g - a • 1)) f g hfainv hgainv a
      (fun x => apply_eq_smul_of_mem_ker f a x.2)
      (fun x => apply_eq_smul_of_mem_ker g a x.2) ea
  have heb : eb.conj (f.restrict hfbinv) = g.restrict hgbinv :=
    conj_restrict_of_smul (W := LinearMap.ker (f - b • 1))
      (W' := LinearMap.ker (g - b • 1)) f g hfbinv hgbinv b
      (fun x => apply_eq_smul_of_mem_ker f b x.2)
      (fun x => apply_eq_smul_of_mem_ker g b x.2) eb
  exact conj_of_isCompl hcomplf hcomplg f g hfainv hfbinv hgainv hgbinv ea eb hea heb

end RootCases

section SingleRoot

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private lemma conj_single_root_one (f g : Module.End ℂ V) (a : ℂ)
    (hf : f = a • 1) (hg : g = a • 1) : ∃ e : V ≃ₗ[ℂ] V, e.conj f = g :=
  ⟨LinearEquiv.refl ℂ V, by rw [hf, hg, LinearEquiv.conj_refl]⟩

private lemma conj_single_root_sq (hdim : finrank ℂ V = 3) (f g : Module.End ℂ V) (a : ℂ)
    (hf2 : (f - a • 1) ^ 2 = 0) (hf : f - a • 1 ≠ 0)
    (hg2 : (g - a • 1) ^ 2 = 0) (hg : g - a • 1 ≠ 0) :
    ∃ e : V ≃ₗ[ℂ] V, e.conj f = g := by
  obtain ⟨e, he⟩ := nilpotent_conj_dim3_sq_zero hdim (f - a • 1) (g - a • 1) hf2 hf hg2 hg
  refine ⟨e, ?_⟩
  have hf' : f = a • 1 + (f - a • 1) := by abel
  have hg' : g = a • 1 + (g - a • 1) := by abel
  rw [hf', hg', conj_add_smul_one e (f - a • 1) a, he]

private lemma conj_single_root_cube (hdim : finrank ℂ V = 3) (f g : Module.End ℂ V) (a : ℂ)
    (hf3 : (f - a • 1) ^ 3 = 0) (hf2 : (f - a • 1) ^ 2 ≠ 0)
    (hg3 : (g - a • 1) ^ 3 = 0) (hg2 : (g - a • 1) ^ 2 ≠ 0) :
    ∃ e : V ≃ₗ[ℂ] V, e.conj f = g := by
  obtain ⟨e, he⟩ := nilpotent_conj_dim3_cube_zero hdim (f - a • 1) (g - a • 1) hf3 hf2 hg3 hg2
  refine ⟨e, ?_⟩
  have hf' : f = a • 1 + (f - a • 1) := by abel
  have hg' : g = a • 1 + (g - a • 1) := by abel
  rw [hf', hg', conj_add_smul_one e (f - a • 1) a, he]

end SingleRoot

section Factor

private lemma monic_factor_root {m : ℂ[X]} (hm : m.Monic) (hd : 0 < m.natDegree) :
    ∃ (a : ℂ) (q : ℂ[X]), m = (X - C a) * q ∧ q.Monic ∧ q.natDegree = m.natDegree - 1 := by
  have hdeg : m.degree ≠ 0 := by
    rw [degree_eq_natDegree hm.ne_zero]
    exact_mod_cast hd.ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root m hdeg
  have hdvd : (X - C a) ∣ m := dvd_iff_isRoot.mpr ha
  obtain ⟨q, rfl⟩ := hdvd
  refine ⟨a, q, rfl, ?_, ?_⟩
  · exact (monic_X_sub_C a).of_mul_monic_left hm
  · have hq0 : q ≠ 0 := by
      intro hq
      rw [hq, mul_zero] at hm
      exact hm.ne_zero rfl
    rw [natDegree_mul (monic_X_sub_C a).ne_zero hq0, natDegree_X_sub_C]
    omega

private lemma monic_natDegree_one {m : ℂ[X]} (hm : m.Monic) (hd : m.natDegree = 1) :
    ∃ a : ℂ, m = X - C a := by
  refine ⟨-(m.coeff 0), ?_⟩
  rw [hm.eq_X_add_C hd]
  simp

end Factor

section Eigenbasis

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private lemma sub_smul_apply_eq (f : Module.End ℂ V) (a b : ℂ) {x : V}
    (hx : x ∈ LinearMap.ker (f - b • 1)) :
    (f - a • 1) x = (b - a) • x := by
  have hfx : f x = b • x := apply_eq_smul_of_mem_ker f b hx
  have h1 : (f - a • 1) x = f x - a • x := by simp
  rw [h1, hfx, ← sub_smul]

private lemma exists_eigenvector_of_isRoot (f : Module.End ℂ V) {a : ℂ}
    (h : (minpoly ℂ f).IsRoot a) : ∃ x, x ∈ LinearMap.ker (f - a • 1) ∧ x ≠ 0 := by
  have hev : f.HasEigenvalue a := Module.End.hasEigenvalue_of_isRoot h
  have hev' : f.eigenspace a ≠ ⊥ := hev
  rw [Module.End.eigenspace_def] at hev'
  exact (Submodule.ne_bot_iff _).mp hev'

set_option linter.flexible false in
private lemma conj_three_distinct (hdim : finrank ℂ V = 3) (f g : Module.End ℂ V)
    {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfa : ∃ u, u ∈ LinearMap.ker (f - a • 1) ∧ u ≠ 0)
    (hfb : ∃ u, u ∈ LinearMap.ker (f - b • 1) ∧ u ≠ 0)
    (hfc : ∃ u, u ∈ LinearMap.ker (f - c • 1) ∧ u ≠ 0)
    (hga : ∃ u, u ∈ LinearMap.ker (g - a • 1) ∧ u ≠ 0)
    (hgb : ∃ u, u ∈ LinearMap.ker (g - b • 1) ∧ u ≠ 0)
    (hgc : ∃ u, u ∈ LinearMap.ker (g - c • 1) ∧ u ≠ 0) :
    ∃ e : V ≃ₗ[ℂ] V, e.conj f = g := by
  obtain ⟨u1, hu1, hu1n⟩ := hfa
  obtain ⟨u2, hu2, hu2n⟩ := hfb
  obtain ⟨u3, hu3, hu3n⟩ := hfc
  obtain ⟨v1, hv1, hv1n⟩ := hga
  obtain ⟨v2, hv2, hv2n⟩ := hgb
  obtain ⟨v3, hv3, hv3n⟩ := hgc
  have hf1 : f u1 = a • u1 := apply_eq_smul_of_mem_ker f a hu1
  have hf2 : f u2 = b • u2 := apply_eq_smul_of_mem_ker f b hu2
  have hf3 : f u3 = c • u3 := apply_eq_smul_of_mem_ker f c hu3
  have hg1 : g v1 = a • v1 := apply_eq_smul_of_mem_ker g a hv1
  have hg2 : g v2 = b • v2 := apply_eq_smul_of_mem_ker g b hv2
  have hg3 : g v3 = c • v3 := apply_eq_smul_of_mem_ker g c hv3
  have indep : ∀ (h : Module.End ℂ V) (x1 x2 x3 : V), x1 ≠ 0 → x2 ≠ 0 → x3 ≠ 0 →
      h x1 = a • x1 → h x2 = b • x2 → h x3 = c • x3 →
      LinearIndependent ℂ ![x1, x2, x3] := by
    intro h x1 x2 x3 hx1 hx2 hx3 h1 h2 h3
    rw [Fintype.linearIndependent_iff]
    intro gr hsum0
    have hsum : gr 0 • x1 + gr 1 • x2 + gr 2 • x3 = 0 := by
      simpa [Fin.sum_univ_three] using hsum0
    have ha1 : (h - a • 1) x1 = 0 := by
      have h' : (h - a • 1) x1 = h x1 - a • x1 := by simp
      rw [h', h1, sub_self]
    have ha2 : (h - a • 1) x2 = (b - a) • x2 := by
      have h' : (h - a • 1) x2 = h x2 - a • x2 := by simp
      rw [h', h2, ← sub_smul]
    have ha3 : (h - a • 1) x3 = (c - a) • x3 := by
      have h' : (h - a • 1) x3 = h x3 - a • x3 := by simp
      rw [h', h3, ← sub_smul]
    have hA : gr 1 • ((b - a) • x2) + gr 2 • ((c - a) • x3) = 0 := by
      have := congrArg (fun y : V => (h - a • 1) y) hsum
      simpa [map_add, map_smul, ha1, ha2, ha3] using this
    have hb2 : (h - b • 1) x2 = 0 := by
      have h' : (h - b • 1) x2 = h x2 - b • x2 := by simp
      rw [h', h2, sub_self]
    have hb3 : (h - b • 1) x3 = (c - b) • x3 := by
      have h' : (h - b • 1) x3 = h x3 - b • x3 := by simp
      rw [h', h3, ← sub_smul]
    have hgr2 : gr 2 = 0 := by
      have hB := congrArg (fun y : V => (h - b • 1) y) hA
      simp [map_add, map_smul, hb2, hb3, smul_smul] at hB
      rcases hB with ((h' | hca) | hcb) | hx
      · exact h'
      · exact absurd (sub_eq_zero.mp hca) hac.symm
      · exact absurd (sub_eq_zero.mp hcb) hbc.symm
      · exact absurd hx hx3
    have hA2 : gr 1 • ((b - a) • x2) = 0 := by simpa [hgr2] using hA
    have hgr1 : gr 1 = 0 := by
      rcases smul_eq_zero.mp hA2 with h' | h'
      · exact h'
      · exfalso
        rcases smul_eq_zero.mp h' with hba | hx
        · exact (Ne.symm hab) (sub_eq_zero.mp hba)
        · exact hx2 hx
    have hsum2 : gr 0 • x1 = 0 := by
      rw [hgr1, hgr2] at hsum
      simpa using hsum
    have hgr0 : gr 0 = 0 := by
      rcases smul_eq_zero.mp hsum2 with h' | h'
      · exact h'
      · exact absurd h' hx1
    intro i
    fin_cases i
    · exact hgr0
    · exact hgr1
    · exact hgr2
  have hli : LinearIndependent ℂ ![u1, u2, u3] := indep f u1 u2 u3 hu1n hu2n hu3n hf1 hf2 hf3
  have hli' : LinearIndependent ℂ ![v1, v2, v3] := indep g v1 v2 v3 hv1n hv2n hv3n hg1 hg2 hg3
  let bf : Basis (Fin 3) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
  let bg : Basis (Fin 3) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank hli' (by rw [Fintype.card_fin, hdim])
  have hbf : ⇑bf = ![u1, u2, u3] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  have hbg : ⇑bg = ![v1, v2, v3] := coe_basisOfLinearIndependentOfCardEqFinrank hli' _
  refine ⟨bf.equiv bg (Equiv.refl (Fin 3)), ?_⟩
  apply conj_of_basis_action bf bg f g !![a, 0, 0; 0, b, 0; 0, 0, c]
  · intro j
    fin_cases j <;> simp [hbf, hf1, hf2, hf3, Fin.sum_univ_three]
  · intro j
    fin_cases j <;> simp [hbg, hg1, hg2, hg3, Fin.sum_univ_three]

end Eigenbasis

section DoubleSimple

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- If `(X-a) ^ 2 (X-b)` annihilates `f` and `f - a` vanishes on `ker (f-a) ^ 2`, then
`(X-a)(X-b)` annihilates `f`. -/
private lemma aeval_mul_eq_zero_of_aeval_sq_mul_eq_zero (f : Module.End ℂ V) {a b : ℂ}
    (hab : a ≠ b) (hm : aeval f ((X - C a) ^ 2 * (X - C b)) = 0)
    (hzero : ∀ x ∈ LinearMap.ker ((f - a • 1) ^ 2), (f - a • 1) x = 0) :
    aeval f ((X - C a) * (X - C b)) = 0 := by
  have hcop : IsCoprime ((X - C a) ^ 2 : ℂ[X]) (X - C b) :=
    (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow_left
  have hcompl : IsCompl (LinearMap.ker ((f - a • 1) ^ 2)) (LinearMap.ker (f - b • 1)) := by
    have h0 := isCompl_ker_aeval_of_isCoprime f hcop (p := (X - C a) ^ 2) (q := X - C b) hm
    rwa [map_pow, aeval_X_sub_C, aeval_X_sub_C] at h0
  have hWa_inv : ∀ x ∈ LinearMap.ker ((f - a • 1) ^ 2),
      (f - a • 1) x ∈ LinearMap.ker ((f - a • 1) ^ 2) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hx' : (f - a • 1) ((f - a • 1) x) = 0 := by
      simpa [pow_two, mul_apply_eq_comp] using hx
    rw [pow_two, mul_apply_eq_comp, hx', map_zero]
  have hM_pres : ∀ x ∈ LinearMap.ker ((f - a • 1) ^ 2),
      (f - b • 1) x ∈ LinearMap.ker ((f - a • 1) ^ 2) := by
    intro x hx
    have hM : (f - b • 1) x = (f - a • 1) x + (a - b) • x := by
      have h1 : (f - b • 1) x = f x - b • x := by simp
      have h2 : (f - a • 1) x = f x - a • x := by simp
      rw [h1, h2, sub_smul]
      abel
    rw [hM]
    exact Submodule.add_mem _ (hWa_inv x hx) (Submodule.smul_mem _ _ hx)
  have hprod : (f - a • 1) * (f - b • 1) = 0 := by
    apply LinearMap.ext
    intro x
    have hxsup : x ∈ LinearMap.ker ((f - a • 1) ^ 2) ⊔ LinearMap.ker (f - b • 1) := by
      rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨xa, hxa, xb, hxb, hxab⟩ := Submodule.mem_sup.mp hxsup
    have hxa0 : (f - a • 1) ((f - b • 1) xa) = 0 := hzero _ (hM_pres xa hxa)
    have hxb0 : (f - b • 1) xb = 0 := by simpa [LinearMap.mem_ker] using hxb
    rw [← hxab, mul_apply_eq_comp]
    rw [map_add]
    rw [map_add]
    rw [hxa0, hxb0]
    simp
  rw [map_mul, aeval_X_sub_C, aeval_X_sub_C]
  exact hprod

set_option linter.flexible false in
private lemma exists_double_simple_basis (hdim : finrank ℂ V = 3) (f : Module.End ℂ V) {a b : ℂ}
    (hab : a ≠ b) (hm : aeval f ((X - C a) ^ 2 * (X - C b)) = 0)
    (hnot : aeval f ((X - C a) * (X - C b)) ≠ 0)
    (hfb : LinearMap.ker (f - b • 1) ≠ ⊥) :
    ∃ β : Basis (Fin 3) ℂ V,
      f (β 0) = a • β 0 ∧ f (β 1) = a • β 1 + β 0 ∧ f (β 2) = b • β 2 := by
  have hNnz : ∃ x, x ∈ LinearMap.ker ((f - a • 1) ^ 2) ∧ (f - a • 1) x ≠ 0 := by
    by_contra h
    push Not at h
    exact hnot (aeval_mul_eq_zero_of_aeval_sq_mul_eq_zero f hab hm h)
  obtain ⟨v, hv, hvn⟩ := hNnz
  obtain ⟨w, hwb, hwn⟩ := (Submodule.ne_bot_iff _).mp hfb
  have hcop : IsCoprime ((X - C a) ^ 2 : ℂ[X]) (X - C b) :=
    (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow_left
  have hcompl : IsCompl (LinearMap.ker ((f - a • 1) ^ 2)) (LinearMap.ker (f - b • 1)) := by
    have h0 := isCompl_ker_aeval_of_isCoprime f hcop (p := (X - C a) ^ 2) (q := X - C b) hm
    rwa [map_pow, aeval_X_sub_C, aeval_X_sub_C] at h0
  set u1 : V := (f - a • 1) v with hu1def
  have hNv : (f - a • 1) ((f - a • 1) v) = 0 := by
    simpa [LinearMap.mem_ker, pow_two, mul_apply_eq_comp] using hv
  have hu1mem : u1 ∈ LinearMap.ker ((f - a • 1) ^ 2) := by
    rw [LinearMap.mem_ker, hu1def, pow_two, mul_apply_eq_comp, hNv, map_zero]
  have hN_u1 : (f - a • 1) u1 = 0 := by
    rw [hu1def]; exact hNv
  have hf0 : f u1 = a • u1 := by
    have h' : (f - a • 1) u1 = f u1 - a • u1 := by simp
    exact sub_eq_zero.mp (by rw [← h']; exact hN_u1)
  have hf1 : f v = a • v + u1 := by
    rw [hu1def]
    have h' : (f - a • 1) v = f v - a • v := by simp
    rw [h', add_comm, sub_add_cancel]
  have hf2 : f w = b • w := apply_eq_smul_of_mem_ker f b hwb
  have hli : LinearIndependent ℂ ![u1, v, w] := by
    rw [Fintype.linearIndependent_iff]
    intro gr hsum0
    have hsum : gr 0 • u1 + gr 1 • v + gr 2 • w = 0 := by
      simpa [Fin.sum_univ_three] using hsum0
    have hyWa : -(gr 2 • w) ∈ LinearMap.ker ((f - a • 1) ^ 2) := by
      have hEq : -(gr 2 • w) = gr 0 • u1 + gr 1 • v := by
        exact neg_eq_of_add_eq_zero_left hsum
      rw [hEq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu1mem) (Submodule.smul_mem _ _ hv)
    have hyWb : -(gr 2 • w) ∈ LinearMap.ker (f - b • 1) :=
      Submodule.neg_mem _ (Submodule.smul_mem _ _ hwb)
    have hy0 : -(gr 2 • w) = 0 := by
      have hmem : -(gr 2 • w) ∈ LinearMap.ker ((f - a • 1) ^ 2) ⊓ LinearMap.ker (f - b • 1) :=
        ⟨hyWa, hyWb⟩
      rw [hcompl.disjoint.eq_bot] at hmem
      simpa using hmem
    have hgr2 : gr 2 = 0 := by
      have h : gr 2 • w = 0 := by simpa using hy0
      rcases smul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h hwn
    have hsum1 : gr 0 • u1 + gr 1 • v = 0 := by
      rw [hgr2] at hsum
      simpa using hsum
    have hNsum := congrArg (fun y : V => (f - a • 1) y) hsum1
    simp [map_add, map_smul, hN_u1] at hNsum
    have hgr1 : gr 1 = 0 := by
      rcases hNsum with h | h
      · exact h
      · exact absurd h hvn
    have hgr0 : gr 0 = 0 := by
      have h : gr 0 • u1 = 0 := by
        rw [hgr1] at hsum1
        simpa using hsum1
      rcases smul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h hvn
    intro i
    fin_cases i
    · exact hgr0
    · exact hgr1
    · exact hgr2
  let β : Basis (Fin 3) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
  have hβ : ⇑β = ![u1, v, w] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  have h0 : β 0 = u1 := by simpa [hβ]
  have h1 : β 1 = v := by simpa [hβ]
  have h2 : β 2 = w := by simpa [hβ]
  refine ⟨β, ?_, ?_, ?_⟩
  · rw [h0]; exact hf0
  · rw [h1, h0]; exact hf1
  · rw [h2]; exact hf2

private lemma conj_double_simple (hdim : finrank ℂ V = 3) (f g : Module.End ℂ V) {a b : ℂ}
    (hab : a ≠ b) (hfm : aeval f ((X - C a) ^ 2 * (X - C b)) = 0)
    (hgm : aeval g ((X - C a) ^ 2 * (X - C b)) = 0)
    (hfnot : aeval f ((X - C a) * (X - C b)) ≠ 0)
    (hgnot : aeval g ((X - C a) * (X - C b)) ≠ 0)
    (hfb : LinearMap.ker (f - b • 1) ≠ ⊥) (hgb : LinearMap.ker (g - b • 1) ≠ ⊥) :
    ∃ e : V ≃ₗ[ℂ] V, e.conj f = g := by
  obtain ⟨bf, hf0, hf1, hf2⟩ := exists_double_simple_basis hdim f hab hfm hfnot hfb
  obtain ⟨bg, hg0, hg1, hg2⟩ := exists_double_simple_basis hdim g hab hgm hgnot hgb
  refine ⟨bf.equiv bg (Equiv.refl (Fin 3)), ?_⟩
  apply conj_of_basis_action bf bg f g !![a, 1, 0; 0, a, 0; 0, 0, b]
  · intro j
    fin_cases j <;> simp [hf0, hf1, hf2, Fin.sum_univ_three, add_comm]
  · intro j
    fin_cases j <;> simp [hg0, hg1, hg2, Fin.sum_univ_three, add_comm]

end DoubleSimple

section Main

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]

private lemma pow_sub_smul_ne_zero_of_minpoly_eq (f : Module.End ℂ V) {a : ℂ} {d k : ℕ}
    (hk : k < d) (hmin : minpoly ℂ f = (X - C a) ^ d) : (f - a • 1) ^ k ≠ 0 := by
  intro hzero
  have h0 : aeval f ((X - C a) ^ k) = 0 := by
    rw [map_pow, aeval_X_sub_C]; exact hzero
  have hdvd : minpoly ℂ f ∣ (X - C a) ^ k := minpoly.dvd ℂ f h0
  have hpow0 : (X - C a : ℂ[X]) ^ k ≠ 0 := pow_ne_zero k (monic_X_sub_C a).ne_zero
  have hle := Polynomial.natDegree_le_of_dvd hdvd hpow0
  simp only [hmin, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle
  omega

private lemma aeval_mul_ne_zero_of_minpoly_eq_sq_mul (f : Module.End ℂ V) {a b : ℂ}
    (hab : a ≠ b) (hmin : minpoly ℂ f = (X - C a) ^ 2 * (X - C b)) :
    aeval f ((X - C a) * (X - C b)) ≠ 0 := by
  intro hzero
  have hdvd : minpoly ℂ f ∣ (X - C a) * (X - C b) := minpoly.dvd ℂ f hzero
  have hprod0 : (X - C a : ℂ[X]) * (X - C b) ≠ 0 :=
    mul_ne_zero (monic_X_sub_C a).ne_zero (monic_X_sub_C b).ne_zero
  have hle := Polynomial.natDegree_le_of_dvd hdvd hprod0
  have hpow0 : (X - C a : ℂ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 (monic_X_sub_C a).ne_zero
  simp only [hmin, Polynomial.natDegree_mul hpow0 (monic_X_sub_C b).ne_zero,
    Polynomial.natDegree_pow,
    Polynomial.natDegree_mul (monic_X_sub_C a).ne_zero (monic_X_sub_C b).ne_zero,
    Polynomial.natDegree_X_sub_C] at hle
  norm_num at hle

private lemma ker_sub_smul_ne_bot_of_isRoot (f : Module.End ℂ V) {b : ℂ}
    (h : (minpoly ℂ f).IsRoot b) : LinearMap.ker (f - b • 1) ≠ ⊥ := by
  obtain ⟨x, hx, hxn⟩ := exists_eigenvector_of_isRoot f h
  exact (Submodule.ne_bot_iff _).mpr ⟨x, hx, hxn⟩

private theorem end_conj_of_charpoly_minpoly_eq (hdim : finrank ℂ V = 3) (f g : Module.End ℂ V)
    (hchar : f.charpoly = g.charpoly) (hmin : minpoly ℂ f = minpoly ℂ g) :
    ∃ e : V ≃ₗ[ℂ] V, e.conj f = g := by
  set m : ℂ[X] := minpoly ℂ f with hm
  have hmg : minpoly ℂ g = m := hmin.symm.trans hm.symm
  have hfm : aeval f m = 0 := by rw [hm]; exact minpoly.aeval ℂ f
  have hgm : aeval g m = 0 := by rw [← hmg]; exact minpoly.aeval ℂ g
  have hmonic : m.Monic := by rw [hm]; exact minpoly.monic (Algebra.IsIntegral.isIntegral f)
  have hdvd : m ∣ f.charpoly := by rw [hm]; exact LinearMap.minpoly_dvd_charpoly f
  have hle3 : m.natDegree ≤ 3 := by
    have h := Polynomial.natDegree_le_of_dvd hdvd (LinearMap.charpoly_monic f).ne_zero
    rwa [LinearMap.charpoly_natDegree, hdim] at h
  have hpos : 0 < m.natDegree := by
    rw [hm]; exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral f)
  have hd : m.natDegree = 1 ∨ m.natDegree = 2 ∨ m.natDegree = 3 := by omega
  rcases hd with hd1 | hd2 | hd3
  · -- degree 1: f = g = a • 1
    obtain ⟨a, hm_eq⟩ := monic_natDegree_one hmonic hd1
    have hf_smul : f = a • 1 := by
      have h : aeval f (X - C a) = 0 := by
        have := hfm; rw [hm_eq] at this; exact this
      rw [aeval_X_sub_C] at h
      exact sub_eq_zero.mp h
    have hg_smul : g = a • 1 := by
      have h : aeval g (X - C a) = 0 := by
        have := hgm; rw [hm_eq] at this; exact this
      rw [aeval_X_sub_C] at h
      exact sub_eq_zero.mp h
    exact conj_single_root_one f g a hf_smul hg_smul
  · -- degree 2
    obtain ⟨a, q, hm_eq, hqmonic, hqdeg⟩ := monic_factor_root hmonic (by omega)
    rw [hd2] at hqdeg
    obtain ⟨b, hq_eq⟩ := monic_natDegree_one hqmonic (by omega)
    have hm_eq2 : m = (X - C a) * (X - C b) := by rw [hm_eq, hq_eq]
    by_cases hab : a = b
    · subst b
      have hm2 : m = (X - C a) ^ 2 := by rw [hm_eq2]; ring
      have hminf : minpoly ℂ f = (X - C a) ^ 2 := by rw [← hm, hm2]
      have hming : minpoly ℂ g = (X - C a) ^ 2 := by rw [hmg, hm2]
      have hf2 : (f - a • 1) ^ 2 = 0 := by
        have h : aeval f ((X - C a) ^ 2) = 0 := by rw [← hminf, ← hm]; exact hfm
        rwa [map_pow, aeval_X_sub_C] at h
      have hf : f - a • 1 ≠ 0 := by
        have h := pow_sub_smul_ne_zero_of_minpoly_eq f (a := a) (d := 2) (k := 1) (by omega) hminf
        simpa using h
      have hg2 : (g - a • 1) ^ 2 = 0 := by
        have h : aeval g ((X - C a) ^ 2) = 0 := by rw [← hming, hmg]; exact hgm
        rwa [map_pow, aeval_X_sub_C] at h
      have hg : g - a • 1 ≠ 0 := by
        have h := pow_sub_smul_ne_zero_of_minpoly_eq g (a := a) (d := 2) (k := 1) (by omega) hming
        simpa using h
      exact conj_single_root_sq hdim f g a hf2 hf hg2 hg
    · -- two distinct roots, squarefree
      have hminf : minpoly ℂ f = (X - C a) * (X - C b) := by rw [← hm, hm_eq2]
      have hming : minpoly ℂ g = (X - C a) * (X - C b) := by rw [hmg, hm_eq2]
      have hfm' : aeval f ((X - C a) * (X - C b)) = 0 := by rw [← hminf, ← hm]; exact hfm
      have hgm' : aeval g ((X - C a) * (X - C b)) = 0 := by rw [← hming, hmg]; exact hgm
      exact conj_two_roots_squarefree hdim f g a b hab hfm' hgm' hchar
  · -- degree 3
    obtain ⟨a, q1, hm_eq, hq1monic, hq1deg⟩ := monic_factor_root hmonic (by omega)
    rw [hd3] at hq1deg
    obtain ⟨b, q2, hq1_eq, hq2monic, hq2deg⟩ := monic_factor_root hq1monic (by omega)
    rw [hq1deg] at hq2deg
    obtain ⟨c, hq2_eq⟩ := monic_natDegree_one hq2monic (by omega)
    have hm_eq3 : m = (X - C a) * ((X - C b) * (X - C c)) := by rw [hm_eq, hq1_eq, hq2_eq]
    by_cases hab : a = b
    · subst b
      by_cases hac : a = c
      · -- triple root (X - a) ^ 3
        subst c
        have hm3 : m = (X - C a) ^ 3 := by rw [hm_eq3]; ring
        have hminf : minpoly ℂ f = (X - C a) ^ 3 := by rw [← hm, hm3]
        have hming : minpoly ℂ g = (X - C a) ^ 3 := by rw [hmg, hm3]
        have hf3 : (f - a • 1) ^ 3 = 0 := by
          have h : aeval f ((X - C a) ^ 3) = 0 := by rw [← hminf, ← hm]; exact hfm
          rwa [map_pow, aeval_X_sub_C] at h
        have hf2 : (f - a • 1) ^ 2 ≠ 0 :=
          pow_sub_smul_ne_zero_of_minpoly_eq f (a := a) (d := 3) (k := 2) (by omega) hminf
        have hg3 : (g - a • 1) ^ 3 = 0 := by
          have h : aeval g ((X - C a) ^ 3) = 0 := by rw [← hming, hmg]; exact hgm
          rwa [map_pow, aeval_X_sub_C] at h
        have hg2 : (g - a • 1) ^ 2 ≠ 0 :=
          pow_sub_smul_ne_zero_of_minpoly_eq g (a := a) (d := 3) (k := 2) (by omega) hming
        exact conj_single_root_cube hdim f g a hf3 hf2 hg3 hg2
      · -- double a, simple c
        have hm3 : m = (X - C a) ^ 2 * (X - C c) := by rw [hm_eq3]; ring
        have hminf : minpoly ℂ f = (X - C a) ^ 2 * (X - C c) := by rw [← hm, hm3]
        have hming : minpoly ℂ g = (X - C a) ^ 2 * (X - C c) := by rw [hmg, hm3]
        have hfm' : aeval f ((X - C a) ^ 2 * (X - C c)) = 0 := by rw [← hminf, ← hm]; exact hfm
        have hgm' : aeval g ((X - C a) ^ 2 * (X - C c)) = 0 := by rw [← hming, hmg]; exact hgm
        have hfnot : aeval f ((X - C a) * (X - C c)) ≠ 0 :=
          aeval_mul_ne_zero_of_minpoly_eq_sq_mul f hac hminf
        have hgnot : aeval g ((X - C a) * (X - C c)) ≠ 0 :=
          aeval_mul_ne_zero_of_minpoly_eq_sq_mul g hac hming
        have hrootf : (minpoly ℂ f).IsRoot c := by rw [hminf]; simp
        have hrootg : (minpoly ℂ g).IsRoot c := by rw [hming]; simp
        exact conj_double_simple hdim f g hac hfm' hgm' hfnot hgnot
          (ker_sub_smul_ne_bot_of_isRoot f hrootf) (ker_sub_smul_ne_bot_of_isRoot g hrootg)
    · by_cases hac : a = c
      · -- double a, simple b
        subst c
        have hm3 : m = (X - C a) ^ 2 * (X - C b) := by rw [hm_eq3]; ring
        have hminf : minpoly ℂ f = (X - C a) ^ 2 * (X - C b) := by rw [← hm, hm3]
        have hming : minpoly ℂ g = (X - C a) ^ 2 * (X - C b) := by rw [hmg, hm3]
        have hfm' : aeval f ((X - C a) ^ 2 * (X - C b)) = 0 := by rw [← hminf, ← hm]; exact hfm
        have hgm' : aeval g ((X - C a) ^ 2 * (X - C b)) = 0 := by rw [← hming, hmg]; exact hgm
        have hfnot : aeval f ((X - C a) * (X - C b)) ≠ 0 :=
          aeval_mul_ne_zero_of_minpoly_eq_sq_mul f hab hminf
        have hgnot : aeval g ((X - C a) * (X - C b)) ≠ 0 :=
          aeval_mul_ne_zero_of_minpoly_eq_sq_mul g hab hming
        have hrootf : (minpoly ℂ f).IsRoot b := by rw [hminf]; simp
        have hrootg : (minpoly ℂ g).IsRoot b := by rw [hming]; simp
        exact conj_double_simple hdim f g hab hfm' hgm' hfnot hgnot
          (ker_sub_smul_ne_bot_of_isRoot f hrootf) (ker_sub_smul_ne_bot_of_isRoot g hrootg)
      · by_cases hbc : b = c
        · -- double b, simple a
          subst c
          have hm3 : m = (X - C b) ^ 2 * (X - C a) := by rw [hm_eq3]; ring
          have hminf : minpoly ℂ f = (X - C b) ^ 2 * (X - C a) := by rw [← hm, hm3]
          have hming : minpoly ℂ g = (X - C b) ^ 2 * (X - C a) := by rw [hmg, hm3]
          have hfm' : aeval f ((X - C b) ^ 2 * (X - C a)) = 0 := by rw [← hminf, ← hm]; exact hfm
          have hgm' : aeval g ((X - C b) ^ 2 * (X - C a)) = 0 := by rw [← hming, hmg]; exact hgm
          have hfnot : aeval f ((X - C b) * (X - C a)) ≠ 0 :=
            aeval_mul_ne_zero_of_minpoly_eq_sq_mul f (Ne.symm hab) hminf
          have hgnot : aeval g ((X - C b) * (X - C a)) ≠ 0 :=
            aeval_mul_ne_zero_of_minpoly_eq_sq_mul g (Ne.symm hab) hming
          have hrootf : (minpoly ℂ f).IsRoot a := by rw [hminf]; simp
          have hrootg : (minpoly ℂ g).IsRoot a := by rw [hming]; simp
          exact conj_double_simple hdim f g (Ne.symm hab) hfm' hgm' hfnot hgnot
            (ker_sub_smul_ne_bot_of_isRoot f hrootf) (ker_sub_smul_ne_bot_of_isRoot g hrootg)
        · -- three distinct roots
          have hminf : minpoly ℂ f = (X - C a) * ((X - C b) * (X - C c)) := by rw [← hm, hm_eq3]
          have hming : minpoly ℂ g = (X - C a) * ((X - C b) * (X - C c)) := by rw [hmg, hm_eq3]
          have hfa : ∃ u, u ∈ LinearMap.ker (f - a • 1) ∧ u ≠ 0 :=
            exists_eigenvector_of_isRoot f (by rw [hminf]; simp)
          have hfb : ∃ u, u ∈ LinearMap.ker (f - b • 1) ∧ u ≠ 0 :=
            exists_eigenvector_of_isRoot f (by rw [hminf]; simp)
          have hfc : ∃ u, u ∈ LinearMap.ker (f - c • 1) ∧ u ≠ 0 :=
            exists_eigenvector_of_isRoot f (by rw [hminf]; simp)
          have hga : ∃ u, u ∈ LinearMap.ker (g - a • 1) ∧ u ≠ 0 :=
            exists_eigenvector_of_isRoot g (by rw [hming]; simp)
          have hgb : ∃ u, u ∈ LinearMap.ker (g - b • 1) ∧ u ≠ 0 :=
            exists_eigenvector_of_isRoot g (by rw [hming]; simp)
          have hgc : ∃ u, u ∈ LinearMap.ker (g - c • 1) ∧ u ≠ 0 :=
            exists_eigenvector_of_isRoot g (by rw [hming]; simp)
          exact conj_three_distinct hdim f g hab hac hbc hfa hfb hfc hga hgb hgc

end Main

private lemma similar_of_conj_toLin' (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∃ e : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ),
      e.conj (Matrix.toLin' A) = Matrix.toLin' B) :
    AreSimilar A B := by
  obtain ⟨e, he⟩ := h
  let hlin : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := e.symm.toLinearMap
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
      have := congrArg (fun T : Module.End ℂ (Fin 3 → ℂ) => T x) he
      simpa [LinearEquiv.conj_apply_apply] using this
    have := congrArg e.symm hx
    simpa [hlin, LinearEquiv.apply_symm_apply] using this

theorem p2_4 : p2_4_stmt := by
  intro A B hchar hmin
  have hchar_end : (Matrix.toLinAlgEquiv' A).charpoly
      = (Matrix.toLinAlgEquiv' B).charpoly := by
    have hA : Matrix.toLinAlgEquiv' A = Matrix.toLin' A := rfl
    have hB : Matrix.toLinAlgEquiv' B = Matrix.toLin' B := rfl
    rw [hA, hB, Matrix.charpoly_toLin', Matrix.charpoly_toLin', hchar]
  have hmin_end : minpoly ℂ (Matrix.toLinAlgEquiv' A)
      = minpoly ℂ (Matrix.toLinAlgEquiv' B) := by
    rw [minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A,
      minpoly.algEquiv_eq Matrix.toLinAlgEquiv' B, hmin]
  have hdim : finrank ℂ (Fin 3 → ℂ) = 3 := Module.finrank_fin_fun ℂ
  obtain ⟨e, he⟩ := end_conj_of_charpoly_minpoly_eq (V := Fin 3 → ℂ) hdim
    (Matrix.toLinAlgEquiv' A) (Matrix.toLinAlgEquiv' B) hchar_end hmin_end
  exact similar_of_conj_toLin' A B ⟨e, he⟩

end

end awesome_exams.ma111.midterm.y2020_spring.p2_4
