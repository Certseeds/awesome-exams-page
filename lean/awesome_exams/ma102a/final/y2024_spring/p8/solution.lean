module

public import awesome_exams.ma102a.final.y2024_spring.p8.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2024_spring.p8

open MeasureTheory Set Filter Topology
open scoped Topology Interval

public section

private lemma openDisk_isOpen : IsOpen openDisk :=
  isOpen_lt (by fun_prop) continuous_const

private lemma D_isCompact : IsCompact D := by
  have hclosed : IsClosed D := isClosed_le (by fun_prop) continuous_const
  have hsub : D ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro p hp
    have h1 : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
    have hx : p.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2]
    have hy : p.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma boundary_isCompact : IsCompact boundary := by
  have hclosed : IsClosed boundary := isClosed_eq (by fun_prop) continuous_const
  have hsub : boundary ⊆ D := fun p hp => le_of_eq hp
  exact D_isCompact.of_isClosed_subset hclosed hsub

private lemma A8_measurable (ε : ℝ) : MeasurableSet (annulus ε) := by
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have : annulus ε = (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) ⁻¹' Icc (ε ^ 2) 1 := by
    ext p; simp [annulus]
  rw [this]
  exact measurableSet_Icc.preimage hcont.measurable

private def annulusR (ε R : ℝ) : Set (ℝ × ℝ) :=
  {p | ε ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2}

private lemma annulusR_measurable (ε R : ℝ) : MeasurableSet (annulusR ε R) := by
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have : annulusR ε R = (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) ⁻¹' Icc (ε ^ 2) (R ^ 2) := by
    ext p; simp [annulusR]
  rw [this]
  exact measurableSet_Icc.preimage hcont.measurable

private lemma polar_symm_sq (r θ : ℝ) :
    (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = r ^ 2 := by
  rw [polarCoord_symm_apply]
  nlinarith [Real.cos_sq_add_sin_sq θ]

private lemma scalar_sq_sum (r θ : ℝ) :
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
  nlinarith [Real.cos_sq_add_sin_sq θ]

private lemma boundary_volume_zero : (volume : Measure (ℝ × ℝ)) boundary = 0 := by
  have hfin : (volume : Measure (ℝ × ℝ)) boundary ≠ ⊤ :=
    boundary_isCompact.measure_lt_top.ne
  have hmeas : MeasurableSet boundary := boundary_isCompact.measurableSet
  have hvol_real : (volume : Measure (ℝ × ℝ)).real boundary = 0 := by
    have h1 : (volume : Measure (ℝ × ℝ)).real boundary =
        ∫ p : ℝ × ℝ, boundary.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) p := by
      rw [MeasureTheory.integral_indicator hmeas, MeasureTheory.setIntegral_const, smul_eq_mul,
        mul_one]
    rw [h1, ← integral_comp_polarCoord_symm (boundary.indicator (fun _ : ℝ × ℝ => (1 : ℝ)))]
    let N : Set (ℝ × ℝ) := ({(1 : ℝ)} : Set ℝ) ×ˢ Set.univ
    have hN : (volume : Measure (ℝ × ℝ)) N = 0 := by
      change (volume.prod volume) (({(1 : ℝ)} : Set ℝ) ×ˢ Set.univ) = 0
      rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hae : ∀ᵐ q ∂(volume.restrict polarCoord.target),
        q.1 • boundary.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) (polarCoord.symm q) = 0 := by
      have haeN : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), q ∉ N :=
        ae_iff.mpr (by simpa using hN)
      have hae_rest : ∀ᵐ q ∂(volume.restrict polarCoord.target), q ∉ N :=
        ae_restrict_of_ae haeN
      have hae_mem : ∀ᵐ q ∂(volume.restrict polarCoord.target), q ∈ polarCoord.target :=
        ae_restrict_mem (by rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo)
      filter_upwards [hae_rest, hae_mem] with q hqN hqT
      have hq1_pos : 0 < q.1 := by
        simpa [polarCoord_target] using hqT.1
      have hq1_ne : q.1 ≠ 1 := by
        intro h
        exact hqN ⟨h, trivial⟩
      have hnotB : polarCoord.symm q ∉ boundary := by
        intro hmem
        have hsq : (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 = 1 := hmem
        rw [polar_symm_sq] at hsq
        have : (q.1 - 1) * (q.1 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact hq1_ne (by linarith)
        · linarith
      rw [Set.indicator_of_notMem hnotB, smul_zero]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero]
  rw [Measure.real] at hvol_real
  exact (ENNReal.toReal_eq_zero_iff _).mp hvol_real |>.resolve_right hfin

private lemma radial_hasDerivAt (f : ℝ × ℝ → ℝ) (hC1 : ContDiffOn ℝ 1 f openDisk)
    {r θ : ℝ} (hpO : (r * Real.cos θ, r * Real.sin θ) ∈ openDisk) :
    HasDerivAt (fun s : ℝ => f (s * Real.cos θ, s * Real.sin θ))
      (Real.cos θ * partialX f (r * Real.cos θ, r * Real.sin θ) +
        Real.sin θ * partialY f (r * Real.cos θ, r * Real.sin θ)) r := by
  have hcos : HasDerivAt (fun s : ℝ => s * Real.cos θ) (Real.cos θ) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
  have hsin : HasDerivAt (fun s : ℝ => s * Real.sin θ) (Real.sin θ) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
  have hline : HasDerivAt (fun s : ℝ => (s * Real.cos θ, s * Real.sin θ))
      (Real.cos θ, Real.sin θ) r := hcos.prodMk hsin
  have hCat : ContDiffAt ℝ 1 f (r * Real.cos θ, r * Real.sin θ) :=
    hC1.contDiffAt (openDisk_isOpen.mem_nhds hpO)
  have hderivP : HasFDerivAt f (fderiv ℝ f (r * Real.cos θ, r * Real.sin θ))
      (r * Real.cos θ, r * Real.sin θ) :=
    (hCat.hasStrictFDerivAt_fderiv one_ne_zero).hasFDerivAt
  have hcomp := hderivP.comp_hasDerivAt r hline
  have hvec : (Real.cos θ, Real.sin θ) =
      Real.cos θ • ((1, 0) : ℝ × ℝ) + Real.sin θ • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hderiv_eq : fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ)
      = Real.cos θ * partialX f (r * Real.cos θ, r * Real.sin θ) +
        Real.sin θ * partialY f (r * Real.cos θ, r * Real.sin θ) := by
    rw [hvec, map_add, map_smul, map_smul]
    simp [partialX, partialY]
  have hcomp' : HasDerivAt (fun s : ℝ => f (s * Real.cos θ, s * Real.sin θ))
      (fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ)) r := by
    simpa [Function.comp_def] using hcomp
  rwa [hderiv_eq] at hcomp'

private lemma radial_FTOC_R (f : ℝ × ℝ → ℝ) (hC1 : ContDiffOn ℝ 1 f openDisk)
    {ε R θ : ℝ} (hε0 : 0 < ε) (hεR : ε ≤ R) (hR1 : R < 1) :
    (∫ r in (ε)..R,
        (Real.cos θ * partialX f (r * Real.cos θ, r * Real.sin θ) +
          Real.sin θ * partialY f (r * Real.cos θ, r * Real.sin θ)))
      = f (R * Real.cos θ, R * Real.sin θ) - f (ε * Real.cos θ, ε * Real.sin θ) := by
  have hfdcont : ContinuousOn (fderiv ℝ f) openDisk :=
    hC1.continuousOn_fderiv_of_isOpen openDisk_isOpen (le_rfl : (1 : WithTop ℕ∞) ≤ 1)
  have hPXcont : ContinuousOn (partialX f) openDisk := by
    unfold partialX
    exact hfdcont.clm_apply continuousOn_const
  have hPYcont : ContinuousOn (partialY f) openDisk := by
    unfold partialY
    exact hfdcont.clm_apply continuousOn_const
  let G : ℝ → ℝ := fun r =>
    Real.cos θ * partialX f (r * Real.cos θ, r * Real.sin θ) +
      Real.sin θ * partialY f (r * Real.cos θ, r * Real.sin θ)
  have hmaps : MapsTo (fun r : ℝ => (r * Real.cos θ, r * Real.sin θ)) (uIcc ε R) openDisk := by
    intro r hr
    have hru : r ∈ Icc ε R := by simpa [uIcc_of_le hεR] using hr
    simp only [openDisk, mem_ofPred_eq]
    rw [scalar_sq_sum]
    have hr0 : 0 ≤ r := by linarith [hru.1]
    have hr1 : r < 1 := lt_of_le_of_lt hru.2 hR1
    nlinarith
  have hderiv : ∀ r ∈ uIcc ε R, HasDerivAt (fun s : ℝ => f (s * Real.cos θ, s * Real.sin θ))
      (G r) r := fun r hr => radial_hasDerivAt f hC1 (hmaps hr)
  have hGcont : ContinuousOn G (uIcc ε R) := by
    have hmap : Continuous (fun r : ℝ => (r * Real.cos θ, r * Real.sin θ)) := by fun_prop
    have hPX : ContinuousOn (fun r : ℝ => partialX f (r * Real.cos θ, r * Real.sin θ))
        (uIcc ε R) :=
      hPXcont.comp hmap.continuousOn hmaps
    have hPY : ContinuousOn (fun r : ℝ => partialY f (r * Real.cos θ, r * Real.sin θ))
        (uIcc ε R) :=
      hPYcont.comp hmap.continuousOn hmaps
    exact (continuousOn_const.mul hPX).add (continuousOn_const.mul hPY)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hGcont.intervalIntegrable

private noncomputable def Tset : Set (ℝ × ℝ) := polarCoord.target
private noncomputable def SsetR (ε R : ℝ) : Set (ℝ × ℝ) :=
  Icc ε R ×ˢ Ioo (-Real.pi) Real.pi

private noncomputable def Gfun (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.cos q.2 * partialX f (q.1 * Real.cos q.2, q.1 * Real.sin q.2) +
    Real.sin q.2 * partialY f (q.1 * Real.cos q.2, q.1 * Real.sin q.2)

private lemma polar_mem_AR {ε R : ℝ} (hε0 : 0 < ε) {r : ℝ} (hr : r ∈ Icc ε R) (θ : ℝ) :
    polarCoord.symm (r, θ) ∈ annulusR ε R := by
  rw [polarCoord_symm_apply]
  simp only [annulusR, mem_ofPred_eq]
  rw [scalar_sq_sum]
  constructor <;> nlinarith [hr.1, hr.2, hε0]

private lemma indicator_Ig_polar_eq_G_R (f : ℝ × ℝ → ℝ) {ε R : ℝ}
    {q : ℝ × ℝ} (hq : q ∈ SsetR ε R) (hε0 : 0 < ε) :
    q.1 • ((annulusR ε R).indicator (integrand f) (polarCoord.symm q)) = Gfun f q := by
  obtain ⟨hqr, _⟩ := hq
  have hrpos : 0 < q.1 := lt_of_lt_of_le hε0 hqr.1
  have hpA : polarCoord.symm q ∈ annulusR ε R := polar_mem_AR hε0 hqr q.2
  have hcoords : polarCoord.symm q =
      (q.1 * Real.cos q.2, q.1 * Real.sin q.2) := polarCoord_symm_apply q
  rw [Set.indicator_of_mem hpA, hcoords]
  simp only [integrand, smul_eq_mul, Gfun]
  rw [scalar_sq_sum]
  field_simp [hrpos.ne']

private lemma Gfun_continuousOn_KR (f : ℝ × ℝ → ℝ)
    (hC1 : ContDiffOn ℝ 1 f openDisk) {ε R : ℝ} (hε0 : 0 < ε) (hR1 : R < 1) :
    ContinuousOn (Gfun f) (Icc ε R ×ˢ Icc (-Real.pi) Real.pi) := by
  have hfdcont : ContinuousOn (fderiv ℝ f) openDisk :=
    hC1.continuousOn_fderiv_of_isOpen openDisk_isOpen (le_rfl : (1 : WithTop ℕ∞) ≤ 1)
  have hPXcont : ContinuousOn (partialX f) openDisk := by
    unfold partialX
    exact hfdcont.clm_apply continuousOn_const
  have hPYcont : ContinuousOn (partialY f) openDisk := by
    unfold partialY
    exact hfdcont.clm_apply continuousOn_const
  have hmap : Continuous (fun q : ℝ × ℝ =>
      (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) := by fun_prop
  have hUX : MapsTo (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      (Icc ε R ×ˢ Icc (-Real.pi) Real.pi) openDisk := by
    intro q hq
    simp only [openDisk, mem_ofPred_eq]
    rw [scalar_sq_sum]
    have hr0 : 0 ≤ q.1 := by linarith [hq.1.1, hε0]
    have hr1 : q.1 < 1 := lt_of_le_of_lt hq.1.2 hR1
    nlinarith
  have hPX : ContinuousOn (fun q : ℝ × ℝ => partialX f (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      (Icc ε R ×ˢ Icc (-Real.pi) Real.pi) :=
    hPXcont.comp hmap.continuousOn hUX
  have hPY : ContinuousOn (fun q : ℝ × ℝ => partialY f (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      (Icc ε R ×ˢ Icc (-Real.pi) Real.pi) :=
    hPYcont.comp hmap.continuousOn hUX
  have hcos : ContinuousOn (fun q : ℝ × ℝ => Real.cos q.2)
      (Icc ε R ×ˢ Icc (-Real.pi) Real.pi) := by fun_prop
  have hsin : ContinuousOn (fun q : ℝ × ℝ => Real.sin q.2)
      (Icc ε R ×ˢ Icc (-Real.pi) Real.pi) := by fun_prop
  exact (hcos.mul hPX).add (hsin.mul hPY)

private lemma interval_to_set_Icc (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ y in a..b, g y = ∫ y in Icc a b, g y := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private noncomputable def FqR (f : ℝ × ℝ → ℝ) (ε R : ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 • ((annulusR ε R).indicator (integrand f) (polarCoord.symm q))

private lemma FqR_eq_zero_on_T_not_S (f : ℝ × ℝ → ℝ) {ε R : ℝ} (hε0 : 0 < ε) (hR0 : 0 < R) :
    ∀ q ∈ Tset, q ∉ SsetR ε R → FqR f ε R q = 0 := by
  intro q hqT hqS
  have hqT' : q.1 ∈ Ioi (0 : ℝ) ∧ q.2 ∈ Ioo (-Real.pi) Real.pi := by
    simpa [Tset, polarCoord_target] using hqT
  have hrpos : 0 < q.1 := hqT'.1
  have hnotIcc : q.1 ∉ Icc ε R := fun hr => hqS ⟨hr, hqT'.2⟩
  have hnotA : polarCoord.symm q ∉ annulusR ε R := by
    intro hp
    have hp' : ε ^ 2 ≤ (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 ∧
        (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 ≤ R ^ 2 := by
      simpa only [annulusR, mem_ofPred_eq] using hp
    rw [polar_symm_sq] at hp'
    apply hnotIcc
    constructor
    · by_contra hlt
      have hqle : q.1 < ε := lt_of_not_ge hlt
      nlinarith [hp'.1]
    · by_contra hgt
      have hqgt : R < q.1 := lt_of_not_ge hgt
      nlinarith [hp'.2]
  simp only [FqR, Set.indicator_of_notMem hnotA, smul_zero]

private lemma polar_formula_R (f : ℝ × ℝ → ℝ) (hC1 : ContDiffOn ℝ 1 f openDisk)
    {ε R : ℝ} (hε0 : 0 < ε) (hεR : ε ≤ R) (hR1 : R < 1) :
    (∫ p in annulusR ε R, integrand f p)
      = ∫ θ in (-Real.pi)..Real.pi,
          (f (R * Real.cos θ, R * Real.sin θ) - f (ε * Real.cos θ, ε * Real.sin θ)) := by
  have hR0 : 0 < R := lt_of_lt_of_le hε0 hεR
  have hAnnMeas : MeasurableSet (annulusR ε R) := annulusR_measurable ε R
  have hTmeas : MeasurableSet Tset := by
    rw [Tset, polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo
  have hSmeas : MeasurableSet (SsetR ε R) :=
    measurableSet_Icc.prod measurableSet_Ioo
  have hA : (∫ p in annulusR ε R, integrand f p) = ∫ q in Tset, FqR f ε R q := by
    have h1 : (∫ p in annulusR ε R, integrand f p)
        = ∫ p : ℝ × ℝ, (annulusR ε R).indicator (integrand f) p :=
      (MeasureTheory.integral_indicator hAnnMeas).symm
    rw [h1]
    exact (integral_comp_polarCoord_symm ((annulusR ε R).indicator (integrand f))).symm
  have hTS : (∫ q in Tset, FqR f ε R q) = ∫ q in SsetR ε R, FqR f ε R q := by
    rw [← MeasureTheory.integral_indicator hTmeas (f := FqR f ε R),
      ← MeasureTheory.integral_indicator hSmeas (f := FqR f ε R)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with q
    by_cases hqS : q ∈ SsetR ε R
    · have hqpos : 0 < q.1 := lt_of_lt_of_le hε0 hqS.1.1
      have hqT : q ∈ Tset := by
        rw [Tset, polarCoord_target]
        exact ⟨hqpos, hqS.2⟩
      rw [Set.indicator_of_mem hqS, Set.indicator_of_mem hqT]
    · rw [Set.indicator_of_notMem hqS]
      by_cases hqT : q ∈ Tset
      · rw [Set.indicator_of_mem hqT]
        exact FqR_eq_zero_on_T_not_S f hε0 hR0 q hqT hqS
      · rw [Set.indicator_of_notMem hqT]
  have hS_G : (∫ q in SsetR ε R, FqR f ε R q) = ∫ q in SsetR ε R, Gfun f q :=
    MeasureTheory.setIntegral_congr_fun hSmeas (fun q hq => indicator_Ig_polar_eq_G_R f hq hε0)
  have hSK : SsetR ε R ⊆ Icc ε R ×ˢ Icc (-Real.pi) Real.pi := fun q hq =>
    ⟨hq.1, ⟨le_of_lt hq.2.1, hq.2.2.le⟩⟩
  have hKcompact : IsCompact (Icc ε R ×ˢ Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.prod isCompact_Icc
  have hGintS : IntegrableOn (Gfun f) (SsetR ε R) (volume : Measure (ℝ × ℝ)) :=
    ((Gfun_continuousOn_KR f hC1 hε0 hR1).integrableOn_compact hKcompact).mono_set hSK
  have hD1 : (∫ q in SsetR ε R, Gfun f q)
      = ∫ r in Icc ε R, ∫ θ in Ioo (-Real.pi) Real.pi, Gfun f (r, θ) :=
    MeasureTheory.setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := Gfun f) hGintS
  let Gswap : ℝ × ℝ → ℝ := fun q => Gfun f (q.2, q.1)
  have hIntSwap : IntegrableOn Gswap (Ioo (-Real.pi) Real.pi ×ˢ Icc ε R)
      (volume : Measure (ℝ × ℝ)) := by
    have hGswap_cont : ContinuousOn Gswap (Icc (-Real.pi) Real.pi ×ˢ Icc ε R) := by
      have hmap : Continuous (fun q : ℝ × ℝ => (q.2, q.1)) := by fun_prop
      have hmaps : MapsTo (fun q : ℝ × ℝ => (q.2, q.1))
          (Icc (-Real.pi) Real.pi ×ˢ Icc ε R) (Icc ε R ×ˢ Icc (-Real.pi) Real.pi) :=
        fun q hq => ⟨hq.2, hq.1⟩
      exact (Gfun_continuousOn_KR f hC1 hε0 hR1).comp hmap.continuousOn hmaps
    have hK' : IsCompact (Icc (-Real.pi) Real.pi ×ˢ Icc ε R) :=
      isCompact_Icc.prod isCompact_Icc
    exact (hGswap_cont.integrableOn_compact hK').mono_set (fun q hq =>
      ⟨⟨le_of_lt hq.1.1, hq.1.2.le⟩, hq.2⟩)
  have hD2 : (∫ r in Icc ε R, ∫ θ in Ioo (-Real.pi) Real.pi, Gfun f (r, θ))
      = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Icc ε R, Gfun f (r, θ) := by
    calc
      (∫ r in Icc ε R, ∫ θ in Ioo (-Real.pi) Real.pi, Gfun f (r, θ))
          = ∫ q in SsetR ε R, Gfun f q := hD1.symm
      _ = ∫ q in Ioo (-Real.pi) Real.pi ×ˢ Icc ε R, Gswap q :=
            MeasureTheory.setIntegral_prod_swap (μ := (volume : Measure ℝ))
              (ν := (volume : Measure ℝ)) (s := Ioo (-Real.pi) Real.pi)
              (t := Icc ε R) (f := Gswap)
      _ = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Icc ε R, Gswap (θ, r) :=
            MeasureTheory.setIntegral_prod (μ := (volume : Measure ℝ))
              (ν := (volume : Measure ℝ)) (f := Gswap) hIntSwap
      _ = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Icc ε R, Gfun f (r, θ) := by
            apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
            intro θ _
            apply setIntegral_congr_fun measurableSet_Icc
            intro r _
            rfl
  have hE : (∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Icc ε R, Gfun f (r, θ))
      = ∫ θ in Ioo (-Real.pi) Real.pi,
          (f (R * Real.cos θ, R * Real.sin θ) - f (ε * Real.cos θ, ε * Real.sin θ)) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    intro θ _
    dsimp only
    rw [← interval_to_set_Icc (fun r => Gfun f (r, θ)) hεR]
    exact radial_FTOC_R f hC1 hε0 hεR hR1
  have hF : (∫ θ in Ioo (-Real.pi) Real.pi,
        (f (R * Real.cos θ, R * Real.sin θ) - f (ε * Real.cos θ, ε * Real.sin θ)))
      = ∫ θ in (-Real.pi)..Real.pi,
          (f (R * Real.cos θ, R * Real.sin θ) - f (ε * Real.cos θ, ε * Real.sin θ)) := by
    have hpi : (-Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
      ← intervalIntegral.integral_of_le hpi]
  calc
    (∫ p in annulusR ε R, integrand f p) = ∫ q in Tset, FqR f ε R q := hA
    _ = ∫ q in SsetR ε R, FqR f ε R q := hTS
    _ = ∫ q in SsetR ε R, Gfun f q := hS_G
    _ = ∫ r in Icc ε R, ∫ θ in Ioo (-Real.pi) Real.pi, Gfun f (r, θ) := hD1
    _ = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Icc ε R, Gfun f (r, θ) := hD2
    _ = ∫ θ in Ioo (-Real.pi) Real.pi,
          (f (R * Real.cos θ, R * Real.sin θ) - f (ε * Real.cos θ, ε * Real.sin θ)) := hE
    _ = ∫ θ in (-Real.pi)..Real.pi,
          (f (R * Real.cos θ, R * Real.sin θ) - f (ε * Real.cos θ, ε * Real.sin θ)) := hF

private lemma polar_formula (f : ℝ × ℝ → ℝ)
    (hfcont : ContinuousOn f D) (hC1 : ContDiffOn ℝ 1 f openDisk)
    (hbou : ∀ p ∈ boundary, f p = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hint : IntegrableOn (integrand f) (annulus ε) volume) :
    (∫ p in annulus ε, integrand f p)
      = - ∫ θ in (-Real.pi)..Real.pi, f (ε * Real.cos θ, ε * Real.sin θ) := by
  have hAnnMeas : MeasurableSet (annulus ε) := A8_measurable ε
  have hint_ind : Integrable ((annulus ε).indicator (integrand f)) volume :=
    (integrable_indicator_iff hAnnMeas).mpr hint
  -- 1. 左侧：R → 1⁻ 时环形域上的积分由控制收敛定理收敛到 annulus ε 上的积分
  have hlhs : Tendsto (fun R : ℝ => ∫ p in annulusR ε R, integrand f p)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ p in annulus ε, integrand f p)) := by
    have heq_int : ∀ R : ℝ, (∫ p in annulusR ε R, integrand f p) =
        ∫ p : ℝ × ℝ, (annulusR ε R).indicator (integrand f) p :=
      fun R => (MeasureTheory.integral_indicator (annulusR_measurable ε R)).symm
    simp_rw [heq_int]
    rw [← MeasureTheory.integral_indicator hAnnMeas]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun p => ‖(annulus ε).indicator (integrand f) p‖) ?_ ?_ hint_ind.norm ?_
    · filter_upwards [Ioo_mem_nhdsLT hε1] with R hR
      have hsub : annulusR ε R ⊆ annulus ε := fun p hp =>
        ⟨hp.1, by nlinarith [hp.2, hR.2, hε0, hR.1]⟩
      exact ((integrable_indicator_iff (annulusR_measurable ε R)).mpr
        (hint.mono_set hsub)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT hε1] with R hR
      filter_upwards with p
      have hsub : annulusR ε R ⊆ annulus ε := fun q hq =>
        ⟨hq.1, by nlinarith [hq.2, hR.2, hε0, hR.1]⟩
      by_cases hp : p ∈ annulusR ε R
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hsub hp)]
      · rw [Set.indicator_of_notMem hp, norm_zero]
        exact norm_nonneg _
    · have haeB : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∉ boundary :=
        ae_iff.mpr (by simpa using boundary_volume_zero)
      filter_upwards [haeB] with p hpB
      by_cases hpA : p ∈ annulus ε
      · have hlt1 : p.1 ^ 2 + p.2 ^ 2 < 1 := lt_of_le_of_ne hpA.2 hpB
        have hsqrt_lt : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < 1 := by
          rw [Real.sqrt_lt' one_pos]
          simpa using hlt1
        have hev_mem : ∀ᶠ R : ℝ in 𝓝[<] (1 : ℝ),
            (annulusR ε R).indicator (integrand f) p =
              (annulus ε).indicator (integrand f) p := by
          filter_upwards [Ioo_mem_nhdsLT hsqrt_lt] with R hR
          have hRpos : 0 ≤ R := le_trans (Real.sqrt_nonneg _) hR.1.le
          have hsq_le : p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 := by
            have hnonneg : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
            have h1 := Real.sq_sqrt hnonneg
            have hsq_nn : 0 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_nonneg _
            nlinarith [hR.1]
          have hpAR : p ∈ annulusR ε R := ⟨hpA.1, hsq_le⟩
          rw [Set.indicator_of_mem hpAR, Set.indicator_of_mem hpA]
        exact tendsto_const_nhds.congr' (hev_mem.mono fun _ h => h.symm)
      · have hev_not : ∀ᶠ R : ℝ in 𝓝[<] (1 : ℝ),
            (annulusR ε R).indicator (integrand f) p =
              (annulus ε).indicator (integrand f) p := by
          filter_upwards [Ioo_mem_nhdsLT hε1] with R hR
          have hsub : annulusR ε R ⊆ annulus ε := fun q hq =>
            ⟨hq.1, by nlinarith [hq.2, hR.2, hε0, hR.1]⟩
          rw [Set.indicator_of_notMem (fun h => hpA (hsub h)),
            Set.indicator_of_notMem hpA]
        exact tendsto_const_nhds.congr' (hev_not.mono fun _ h => h.symm)
  -- 2. 右侧：R → 1⁻ 时沿圆周的边界积分趋于 0（因 f 在紧盘 D 上一致连续且在边界取零）
  have hunif : UniformContinuousOn f D :=
    D_isCompact.uniformContinuousOn_of_continuous hfcont
  have hε_int : IntervalIntegrable (fun θ : ℝ => f (ε * Real.cos θ, ε * Real.sin θ))
      volume (-Real.pi) Real.pi := by
    have hmap : Continuous (fun θ : ℝ => (ε * Real.cos θ, ε * Real.sin θ)) := by fun_prop
    have hmaps : MapsTo (fun θ : ℝ => (ε * Real.cos θ, ε * Real.sin θ))
        (uIcc (-Real.pi) Real.pi) D := by
      intro θ _
      simp only [D, mem_ofPred_eq]
      rw [scalar_sq_sum]
      nlinarith
    exact (hfcont.comp hmap.continuousOn hmaps).intervalIntegrable
  have hrhs_R : Tendsto (fun R : ℝ => ∫ θ in (-Real.pi)..Real.pi,
      f (R * Real.cos θ, R * Real.sin θ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let C : ℝ := δ / (2 * (2 * Real.pi) + 1)
    have hCpos : 0 < C := div_pos hδ (by linarith [Real.pi_pos])
    obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.mp hunif C hCpos
    have hlb_lt : max 0 (1 - η) < 1 := max_lt one_pos (by linarith)
    filter_upwards [Ioo_mem_nhdsLT hlb_lt] with R hR
    have hR0 : 0 ≤ R := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hR.1)
    have hR1 : R < 1 := hR.2
    have h1mR : 1 - R < η := by
      have : 1 - η < R := lt_of_le_of_lt (le_max_right _ _) hR.1
      linarith
    have hbound : ∀ θ ∈ uIoc (-Real.pi) Real.pi,
        ‖f (R * Real.cos θ, R * Real.sin θ)‖ ≤ C := by
      intro θ _
      have hpR : (R * Real.cos θ, R * Real.sin θ) ∈ D := by
        simp only [D, mem_ofPred_eq]; rw [scalar_sq_sum]; nlinarith
      have hp1 : (Real.cos θ, Real.sin θ) ∈ D := by
        simp only [D, mem_ofPred_eq]; linarith [Real.cos_sq_add_sin_sq θ]
      have hpB : (Real.cos θ, Real.sin θ) ∈ boundary := by
        simp only [boundary, mem_ofPred_eq]; exact Real.cos_sq_add_sin_sq θ
      have hdist_pt : dist (R * Real.cos θ, R * Real.sin θ) (Real.cos θ, Real.sin θ) < η := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have h1 : |R * Real.cos θ - Real.cos θ| ≤ 1 - R := by
          rw [show R * Real.cos θ - Real.cos θ = -(1 - R) * Real.cos θ by ring,
            abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 1 - R)]
          nlinarith [Real.abs_cos_le_one θ]
        have h2 : |R * Real.sin θ - Real.sin θ| ≤ 1 - R := by
          rw [show R * Real.sin θ - Real.sin θ = -(1 - R) * Real.sin θ by ring,
            abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 1 - R)]
          nlinarith [Real.abs_sin_le_one θ]
        exact lt_of_le_of_lt (max_le h1 h2) h1mR
      have hfd := hη _ hpR _ hp1 hdist_pt
      rw [hbou _ hpB, Real.dist_eq, sub_zero] at hfd
      simpa [Real.norm_eq_abs] using hfd.le
    have hnorm_int : ‖∫ θ in (-Real.pi)..Real.pi, f (R * Real.cos θ, R * Real.sin θ)‖
        ≤ C * |Real.pi - (-Real.pi)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hlen_abs : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
      rw [show Real.pi - (-Real.pi) = 2 * Real.pi by ring]
      exact abs_of_pos (by linarith [Real.pi_pos])
    have hlt : C * |Real.pi - (-Real.pi)| < δ := by
      rw [hlen_abs]
      dsimp [C]
      have hden : 0 < 2 * (2 * Real.pi) + 1 := by linarith [Real.pi_pos]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [hδ, Real.pi_pos]
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    exact lt_of_le_of_lt hnorm_int hlt
  have hrhs : Tendsto (fun R : ℝ => ∫ θ in (-Real.pi)..Real.pi,
      (f (R * Real.cos θ, R * Real.sin θ) - f (ε * Real.cos θ, ε * Real.sin θ)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (- ∫ θ in (-Real.pi)..Real.pi, f (ε * Real.cos θ, ε * Real.sin θ))) := by
    have hsub : Tendsto (fun R : ℝ =>
        (∫ θ in (-Real.pi)..Real.pi, f (R * Real.cos θ, R * Real.sin θ)) -
          ∫ θ in (-Real.pi)..Real.pi, f (ε * Real.cos θ, ε * Real.sin θ))
        (𝓝[<] (1 : ℝ))
        (𝓝 (0 - ∫ θ in (-Real.pi)..Real.pi, f (ε * Real.cos θ, ε * Real.sin θ))) :=
      hrhs_R.sub tendsto_const_nhds
    rw [zero_sub] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hε1] with R hR
    have hR_int : IntervalIntegrable (fun θ : ℝ => f (R * Real.cos θ, R * Real.sin θ))
        volume (-Real.pi) Real.pi := by
      have hmap : Continuous (fun θ : ℝ => (R * Real.cos θ, R * Real.sin θ)) := by fun_prop
      have hmaps : MapsTo (fun θ : ℝ => (R * Real.cos θ, R * Real.sin θ))
          (uIcc (-Real.pi) Real.pi) D := by
        intro θ _
        simp only [D, mem_ofPred_eq]; rw [scalar_sq_sum]; nlinarith [hR.1, hR.2]
      exact (hfcont.comp hmap.continuousOn hmaps).intervalIntegrable
    exact (intervalIntegral.integral_sub hR_int hε_int).symm
  -- 3. 在 R ∈ (ε, 1) 上左右两侧相等，由极限唯一性得等式
  have heq_ev : (fun R : ℝ => ∫ p in annulusR ε R, integrand f p) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun R : ℝ => ∫ θ in (-Real.pi)..Real.pi,
        (f (R * Real.cos θ, R * Real.sin θ) - f (ε * Real.cos θ, ε * Real.sin θ))) := by
    filter_upwards [Ioo_mem_nhdsLT hε1] with R hR
    exact polar_formula_R f hC1 hε0 hR.1.le hR.2
  exact tendsto_nhds_unique (hlhs.congr' heq_ev) hrhs

private lemma tendsto_theta_integral (f : ℝ × ℝ → ℝ) (hfcont : ContinuousOn f D) :
    Tendsto (fun ε : ℝ => ∫ θ in (-Real.pi)..Real.pi,
        f (ε * Real.cos θ, ε * Real.sin θ))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi * f (0 : ℝ × ℝ))) := by
  have hzeroO : (0 : ℝ × ℝ) ∈ openDisk := by
    simp only [openDisk, mem_ofPred_eq]; norm_num
  have hOsub : openDisk ⊆ D := by
    intro p hp
    exact le_of_lt (show p.1 ^ 2 + p.2 ^ 2 < 1 from hp)
  have hCAt0 : ContinuousAt f (0 : ℝ × ℝ) :=
    (hfcont.mono hOsub).continuousAt (openDisk_isOpen.mem_nhds hzeroO)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let C : ℝ := δ / (2 * (2 * Real.pi) + 1)
  have hCpos : 0 < C := div_pos hδ (by linarith [Real.pi_pos])
  obtain ⟨η0, hη0pos, hη0⟩ := (Metric.continuousAt_iff.mp hCAt0) C hCpos
  let η : ℝ := min η0 1
  have hηpos : 0 < η := lt_min hη0pos one_pos
  have hη_le_η0 : η ≤ η0 := min_le_left _ _
  have hη_le_1 : η ≤ 1 := min_le_right _ _
  filter_upwards [Ioo_mem_nhdsGT hηpos] with ε hε
  have hεpos : 0 < ε := hε.1
  have hεlt : ε < η := hε.2
  have hpt_norm : ∀ θ : ℝ, ‖(ε * Real.cos θ, ε * Real.sin θ)‖ ≤ ε := by
    intro θ
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |ε * Real.cos θ| ≤ ε := by
      rw [abs_mul, abs_of_pos hεpos]
      nlinarith [Real.abs_cos_le_one θ, hεpos]
    have h2 : |ε * Real.sin θ| ≤ ε := by
      rw [abs_mul, abs_of_pos hεpos]
      nlinarith [Real.abs_sin_le_one θ, hεpos]
    exact max_le h1 h2
  have hUX : MapsTo (fun θ : ℝ => (ε * Real.cos θ, ε * Real.sin θ))
      (uIcc (-Real.pi) Real.pi) D := by
    intro θ _
    simp only [D, mem_ofPred_eq]
    rw [scalar_sq_sum]
    have : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hεlt hη_le_1)
    nlinarith
  have hmapcont : Continuous (fun θ : ℝ => (ε * Real.cos θ, ε * Real.sin θ)) := by fun_prop
  have hfint : IntervalIntegrable (fun θ : ℝ => f (ε * Real.cos θ, ε * Real.sin θ))
      volume (-Real.pi) Real.pi :=
    (hfcont.comp hmapcont.continuousOn hUX).intervalIntegrable
  have hconstint : IntervalIntegrable (fun _ : ℝ => f (0 : ℝ × ℝ)) volume (-Real.pi) Real.pi :=
    intervalIntegrable_const
  have hbound : ∀ θ ∈ uIoc (-Real.pi) Real.pi,
      ‖f (ε * Real.cos θ, ε * Real.sin θ) - f (0 : ℝ × ℝ)‖ ≤ C := by
    intro θ _
    have hdist := hη0 (x := (ε * Real.cos θ, ε * Real.sin θ)) (by
      rw [dist_eq_norm, sub_zero]
      exact lt_of_le_of_lt (hpt_norm θ) (lt_of_lt_of_le hεlt hη_le_η0))
    simpa [Real.dist_eq, Real.norm_eq_abs] using hdist.le
  have hnorm_int : ‖∫ θ in (-Real.pi)..Real.pi,
      (f (ε * Real.cos θ, ε * Real.sin θ) - f (0 : ℝ × ℝ))‖
      ≤ C * |Real.pi - (-Real.pi)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hconstval : (∫ θ in (-Real.pi)..Real.pi, f (0 : ℝ × ℝ))
      = 2 * Real.pi * f (0 : ℝ × ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
    rw [hlen, mul_comm]
  have hdiff : (∫ θ in (-Real.pi)..Real.pi, f (ε * Real.cos θ, ε * Real.sin θ))
      - 2 * Real.pi * f (0 : ℝ × ℝ)
      = ∫ θ in (-Real.pi)..Real.pi,
          (f (ε * Real.cos θ, ε * Real.sin θ) - f (0 : ℝ × ℝ)) := by
    rw [← hconstval, ← intervalIntegral.integral_sub hfint hconstint]
  have hlen_abs : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
    rw [show Real.pi - (-Real.pi) = 2 * Real.pi by ring]
    exact abs_of_pos (by linarith [Real.pi_pos])
  have hdiff_lt : C * |Real.pi - (-Real.pi)| < δ := by
    rw [hlen_abs]
    dsimp [C]
    have hden : 0 < 2 * (2 * Real.pi) + 1 := by linarith [Real.pi_pos]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [hδ, Real.pi_pos]
  rw [Real.dist_eq, hdiff, ← Real.norm_eq_abs]
  exact lt_of_le_of_lt hnorm_int hdiff_lt

/-- 第 8 题：在闭盘连续、内部 $C^1$、边界为零且环形域上可积条件下，极限等于 $-2\pi f(0,0)$。 -/
theorem p8 : p8_stmt := by
  intro f hfcont hC1 hbou hint
  have hev_formula : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in annulus ε, integrand f p)
        = - ∫ θ in (-Real.pi)..Real.pi, f (ε * Real.cos θ, ε * Real.sin θ) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact polar_formula f hfcont hC1 hbou hε.1 hε.2 (hint ε hε.1 hε.2)
  have htend := (tendsto_theta_integral f hfcont).neg
  have hz : (0 : ℝ × ℝ) = (0, 0) := by ext <;> simp
  have htarget : -(2 * Real.pi * f (0 : ℝ × ℝ)) = -2 * Real.pi * f (0, 0) := by
    rw [hz]; ring
  rw [htarget] at htend
  exact htend.congr' (hev_formula.mono fun _ h => h.symm)

end

end awesome_exams.ma102a.final.y2024_spring.p8
