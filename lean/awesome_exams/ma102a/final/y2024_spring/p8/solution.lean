module

public import awesome_exams.ma102a.final.y2024_spring.p8.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2024_spring.p8

open MeasureTheory Set Filter Topology
open scoped Topology Interval

public section

private lemma A8_measurable (ε : ℝ) : MeasurableSet (annulus ε) := by
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have : annulus ε = (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) ⁻¹' Icc (ε ^ 2) 1 := by
    ext p; simp [annulus]
  rw [this]
  exact measurableSet_Icc.preimage hcont.measurable

private lemma polar_symm_sq (r θ : ℝ) :
    (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = r ^ 2 := by
  rw [polarCoord_symm_apply]
  nlinarith [Real.cos_sq_add_sin_sq θ]

private lemma radial_hasDerivAt (f : ℝ × ℝ → ℝ) (hC1 : C1OnNeighborhoodOfDisk f)
    {r θ : ℝ} (hpD : (r * Real.cos θ, r * Real.sin θ) ∈ D) :
    HasDerivAt (fun s : ℝ => f (s * Real.cos θ, s * Real.sin θ))
      (Real.cos θ * partialX f (r * Real.cos θ, r * Real.sin θ) +
        Real.sin θ * partialY f (r * Real.cos θ, r * Real.sin θ)) r := by
  obtain ⟨U, hUopen, hDsub, hC⟩ := hC1
  have hcos : HasDerivAt (fun s : ℝ => s * Real.cos θ) (Real.cos θ) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
  have hsin : HasDerivAt (fun s : ℝ => s * Real.sin θ) (Real.sin θ) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
  have hline : HasDerivAt (fun s : ℝ => (s * Real.cos θ, s * Real.sin θ))
      (Real.cos θ, Real.sin θ) r := hcos.prodMk hsin
  have hpU : (r * Real.cos θ, r * Real.sin θ) ∈ U := hDsub hpD
  have hCat : ContDiffAt ℝ 1 f (r * Real.cos θ, r * Real.sin θ) :=
    hC.contDiffAt (hUopen.mem_nhds hpU)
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

private lemma scalar_sq_sum (r θ : ℝ) :
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
  nlinarith [Real.cos_sq_add_sin_sq θ]

private lemma radial_FTOC (f : ℝ × ℝ → ℝ) (hC1 : C1OnNeighborhoodOfDisk f)
    (hbou : ∀ p ∈ boundary, f p = 0) {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ r in (ε)..1,
        (Real.cos θ * partialX f (r * Real.cos θ, r * Real.sin θ) +
          Real.sin θ * partialY f (r * Real.cos θ, r * Real.sin θ)))
      = - f (ε * Real.cos θ, ε * Real.sin θ) := by
  have hC1copy : C1OnNeighborhoodOfDisk f := hC1
  obtain ⟨U, hUopen, hDsub, hC⟩ := hC1
  have hfdcont : ContinuousOn (fderiv ℝ f) U :=
    hC.continuousOn_fderiv_of_isOpen hUopen (le_rfl : (1 : WithTop ℕ∞) ≤ 1)
  have hPXcont : ContinuousOn (partialX f) U := by
    unfold partialX
    exact hfdcont.clm_apply continuousOn_const
  have hPYcont : ContinuousOn (partialY f) U := by
    unfold partialY
    exact hfdcont.clm_apply continuousOn_const
  let G : ℝ → ℝ := fun r =>
    Real.cos θ * partialX f (r * Real.cos θ, r * Real.sin θ) +
      Real.sin θ * partialY f (r * Real.cos θ, r * Real.sin θ)
  have hderiv : ∀ r ∈ uIcc ε 1, HasDerivAt (fun s : ℝ => f (s * Real.cos θ, s * Real.sin θ))
      (G r) r := by
    intro r hr
    have hru : r ∈ Icc ε 1 := by
      simpa [uIcc_of_le hε1] using hr
    have hr0 : 0 ≤ r := by linarith [hru.1]
    have hr1 : r ≤ 1 := hru.2
    have hsq : r ^ 2 ≤ 1 := by
      have : 0 ≤ r := hr0
      nlinarith [sq_nonneg (r - 1)]
    have hpD : (r * Real.cos θ, r * Real.sin θ) ∈ D := by
      simp only [D, mem_ofPred_eq]
      rw [scalar_sq_sum]
      exact hsq
    exact radial_hasDerivAt f hC1copy hpD
  have hGcont : ContinuousOn G (uIcc ε 1) := by
    have hmap : Continuous (fun r : ℝ => (r * Real.cos θ, r * Real.sin θ)) := by fun_prop
    have hUX : MapsTo (fun r : ℝ => (r * Real.cos θ, r * Real.sin θ)) (uIcc ε 1) U := by
      intro r hr
      apply hDsub
      simp only [D, mem_ofPred_eq]
      rw [scalar_sq_sum]
      have hru : r ∈ Icc ε 1 := by simpa [uIcc_of_le hε1] using hr
      have hr0 : 0 ≤ r := by linarith [hru.1]
      nlinarith [hru.2, sq_nonneg (r - 1)]
    have hPX : ContinuousOn (fun r : ℝ => partialX f (r * Real.cos θ, r * Real.sin θ))
        (uIcc ε 1) :=
      hPXcont.comp hmap.continuousOn hUX
    have hPY : ContinuousOn (fun r : ℝ => partialY f (r * Real.cos θ, r * Real.sin θ))
        (uIcc ε 1) :=
      hPYcont.comp hmap.continuousOn hUX
    exact (continuousOn_const.mul hPX).add (continuousOn_const.mul hPY)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hGcont.intervalIntegrable
  have h1 : f (1 * Real.cos θ, 1 * Real.sin θ) = 0 := by
    have hmem : (1 * Real.cos θ, 1 * Real.sin θ) ∈ boundary := by
      simp only [boundary, mem_ofPred_eq]
      norm_num
    have := hbou _ hmem
    simpa using this
  have hFTC' : ∫ r in (ε)..1, G r =
      f (1 * Real.cos θ, 1 * Real.sin θ) - f (ε * Real.cos θ, ε * Real.sin θ) := by
    simpa [G] using hFTC
  rw [hFTC', h1]
  ring

private noncomputable def Tset : Set (ℝ × ℝ) := polarCoord.target
private noncomputable def Sset (ε : ℝ) : Set (ℝ × ℝ) :=
  Icc ε 1 ×ˢ Ioo (-Real.pi) Real.pi

private noncomputable def Gfun (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.cos q.2 * partialX f (q.1 * Real.cos q.2, q.1 * Real.sin q.2) +
    Real.sin q.2 * partialY f (q.1 * Real.cos q.2, q.1 * Real.sin q.2)

private lemma polar_mem_A {ε : ℝ} (hε0 : 0 < ε) {r : ℝ} (hr : r ∈ Icc ε 1) (θ : ℝ) :
    polarCoord.symm (r, θ) ∈ annulus ε := by
  rw [polarCoord_symm_apply]
  simp only [annulus, mem_ofPred_eq]
  rw [scalar_sq_sum]
  constructor <;> nlinarith [hr.1, hr.2, hε0, sq_nonneg (r - 1)]

private lemma indicator_Ig_polar_eq_G (f : ℝ × ℝ → ℝ) {ε : ℝ}
    {q : ℝ × ℝ} (hq : q ∈ Sset ε) (hε0 : 0 < ε) :
    q.1 • ((annulus ε).indicator (integrand f) (polarCoord.symm q)) = Gfun f q := by
  obtain ⟨hqr, hqθ⟩ := hq
  have hrpos : 0 < q.1 := lt_of_lt_of_le hε0 hqr.1
  have hpA : polarCoord.symm q ∈ annulus ε := polar_mem_A hε0 hqr q.2
  have hcoords : polarCoord.symm q =
      (q.1 * Real.cos q.2, q.1 * Real.sin q.2) := polarCoord_symm_apply q
  rw [Set.indicator_of_mem hpA, hcoords]
  simp only [integrand, smul_eq_mul, Gfun]
  have hden : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 :=
    scalar_sq_sum q.1 q.2
  rw [hden]
  field_simp [hrpos.ne']

private lemma Gfun_continuousOn_K (f : ℝ × ℝ → ℝ)
    (hC1 : C1OnNeighborhoodOfDisk f) {ε : ℝ} (hε0 : 0 < ε) :
    ContinuousOn (Gfun f) (Icc ε 1 ×ˢ Icc (-Real.pi) Real.pi) := by
  obtain ⟨U, hUopen, hDsub, hC⟩ := hC1
  have hfdcont : ContinuousOn (fderiv ℝ f) U :=
    hC.continuousOn_fderiv_of_isOpen hUopen (le_rfl : (1 : WithTop ℕ∞) ≤ 1)
  have hPXcont : ContinuousOn (partialX f) U := by
    unfold partialX
    exact hfdcont.clm_apply continuousOn_const
  have hPYcont : ContinuousOn (partialY f) U := by
    unfold partialY
    exact hfdcont.clm_apply continuousOn_const
  have hmap : Continuous (fun q : ℝ × ℝ =>
      (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) := by fun_prop
  have hUX : MapsTo (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      (Icc ε 1 ×ˢ Icc (-Real.pi) Real.pi) U := by
    intro q hq
    apply hDsub
    simp only [D, mem_ofPred_eq]
    have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 :=
      scalar_sq_sum q.1 q.2
    rw [hsq]
    have hr := hq.1
    have hr0 : 0 ≤ q.1 := by linarith [hr.1, hε0]
    nlinarith [hr.2, sq_nonneg q.1, sq_nonneg (q.1 - 1)]
  have hPX : ContinuousOn (fun q : ℝ × ℝ => partialX f (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      (Icc ε 1 ×ˢ Icc (-Real.pi) Real.pi) :=
    hPXcont.comp hmap.continuousOn hUX
  have hPY : ContinuousOn (fun q : ℝ × ℝ => partialY f (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      (Icc ε 1 ×ˢ Icc (-Real.pi) Real.pi) :=
    hPYcont.comp hmap.continuousOn hUX
  have hcos : ContinuousOn (fun q : ℝ × ℝ => Real.cos q.2)
      (Icc ε 1 ×ˢ Icc (-Real.pi) Real.pi) := by fun_prop
  have hsin : ContinuousOn (fun q : ℝ × ℝ => Real.sin q.2)
      (Icc ε 1 ×ˢ Icc (-Real.pi) Real.pi) := by fun_prop
  exact (hcos.mul hPX).add (hsin.mul hPY)

private lemma interval_to_set_Icc (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ y in a..b, g y = ∫ y in Icc a b, g y := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private noncomputable def Fq (f : ℝ × ℝ → ℝ) (ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 • ((annulus ε).indicator (integrand f) (polarCoord.symm q))

private lemma Fq_eq_zero_on_T_not_S (f : ℝ × ℝ → ℝ) {ε : ℝ} (_hε1 : ε ≤ 1) :
    ∀ q ∈ Tset, q ∉ Sset ε → Fq f ε q = 0 := by
  intro q hqT hqS
  have hqT' : q.1 ∈ Ioi (0 : ℝ) ∧ q.2 ∈ Ioo (-Real.pi) Real.pi := by
    simpa [Tset, polarCoord_target] using hqT
  have hrpos : 0 < q.1 := hqT'.1
  have hnotIcc : q.1 ∉ Icc ε 1 := by
    intro hr
    apply hqS
    exact ⟨hr, hqT'.2⟩
  have hnotA : polarCoord.symm q ∉ annulus ε := by
    intro hp
    have hp' : ε ^ 2 ≤ (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 ∧
        (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 ≤ 1 := by
      simpa only [annulus, mem_ofPred_eq] using hp
    have hsq : (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 = q.1 ^ 2 :=
      polar_symm_sq q.1 q.2
    rw [hsq] at hp'
    apply hnotIcc
    constructor
    · by_contra hlt
      have hqle : q.1 < ε := lt_of_not_ge hlt
      have hsq_lt : q.1 ^ 2 < ε ^ 2 := by nlinarith
      linarith [hp'.1]
    · by_contra hgt
      have hqgt : 1 < q.1 := lt_of_not_ge hgt
      have hsq_gt : 1 < q.1 ^ 2 := by nlinarith
      linarith [hp'.2]
  simp only [Fq, Set.indicator_of_notMem hnotA, smul_zero]

private lemma Fq_eq_G_on_S (f : ℝ × ℝ → ℝ) {ε : ℝ} (hε0 : 0 < ε) :
    ∀ q ∈ Sset ε, Fq f ε q = Gfun f q := by
  intro q hq
  exact indicator_Ig_polar_eq_G f hq hε0

private lemma polar_formula (f : ℝ × ℝ → ℝ) (hC1 : C1OnNeighborhoodOfDisk f)
    (hbou : ∀ p ∈ boundary, f p = 0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ p in annulus ε, integrand f p)
      = - ∫ θ in (-Real.pi)..Real.pi, f (ε * Real.cos θ, ε * Real.sin θ) := by
  have hAnnMeas : MeasurableSet (annulus ε) := A8_measurable ε
  have hTmeas : MeasurableSet Tset := by
    rw [Tset, polarCoord_target]
    exact (measurableSet_Ioi.prod measurableSet_Ioo)
  have hSmeas : MeasurableSet (Sset ε) :=
    measurableSet_Icc.prod measurableSet_Ioo
  -- A: 利用极坐标变换把环形区域积分化为参数域上的积分
  have hA : (∫ p in annulus ε, integrand f p) = ∫ q in Tset, Fq f ε q := by
    have h1 : (∫ p in annulus ε, integrand f p)
        = ∫ p : ℝ × ℝ, (annulus ε).indicator (integrand f) p :=
      (MeasureTheory.integral_indicator hAnnMeas).symm
    rw [h1]
    exact (integral_comp_polarCoord_symm ((annulus ε).indicator (integrand f))).symm
  -- B: 在 $Tset$ 上除 $Sset ε$ 外被积函数为零
  have hTS : (∫ q in Tset, Fq f ε q) = ∫ q in Sset ε, Fq f ε q := by
    rw [← MeasureTheory.integral_indicator hTmeas (f := Fq f ε),
      ← MeasureTheory.integral_indicator hSmeas (f := Fq f ε)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with q
    by_cases hqS : q ∈ Sset ε
    · have hqSr : q.1 ∈ Icc ε 1 := hqS.1
      have hqpos : 0 < q.1 := lt_of_lt_of_le hε0 hqSr.1
      have hqT : q ∈ Tset := by
        rw [Tset, polarCoord_target]
        exact ⟨hqpos, hqS.2⟩
      rw [Set.indicator_of_mem hqS, Set.indicator_of_mem hqT]
    · rw [Set.indicator_of_notMem hqS]
      by_cases hqT : q ∈ Tset
      · rw [Set.indicator_of_mem hqT]
        exact Fq_eq_zero_on_T_not_S f hε1 q hqT hqS
      · rw [Set.indicator_of_notMem hqT]
  -- C: 在 $Sset ε$ 上化为 $Gfun$
  have hS_G : (∫ q in Sset ε, Fq f ε q) = ∫ q in Sset ε, Gfun f q :=
    MeasureTheory.setIntegral_congr_fun hSmeas (fun q hq => Fq_eq_G_on_S f hε0 q hq)
  have hSK : Sset ε ⊆ Icc ε 1 ×ˢ Icc (-Real.pi) Real.pi := by
    intro q hq
    exact ⟨hq.1, ⟨le_of_lt hq.2.1, hq.2.2.le⟩⟩
  have hKcompact : IsCompact (Icc ε 1 ×ˢ Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.prod isCompact_Icc
  have hGintK : IntegrableOn (Gfun f) (Icc ε 1 ×ˢ Icc (-Real.pi) Real.pi)
      (volume : Measure (ℝ × ℝ)) :=
    (Gfun_continuousOn_K f hC1 hε0).integrableOn_compact hKcompact
  have hGintS : IntegrableOn (Gfun f) (Sset ε) (volume : Measure (ℝ × ℝ)) :=
    hGintK.mono_set hSK
  -- D: 用 Fubini 写成先对 $r$ 后对 $θ$ 的积分
  have hD1 : (∫ q in Sset ε, Gfun f q)
      = ∫ r in Icc ε 1, ∫ θ in Ioo (-Real.pi) Real.pi, Gfun f (r, θ) := by
    exact MeasureTheory.setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := Gfun f) hGintS
  let Gswap : ℝ × ℝ → ℝ := fun q => Gfun f (q.2, q.1)
  have hIntSwap : IntegrableOn Gswap (Ioo (-Real.pi) Real.pi ×ˢ Icc ε 1)
      (volume : Measure (ℝ × ℝ)) := by
    have hGswap_cont : ContinuousOn Gswap (Icc (-Real.pi) Real.pi ×ˢ Icc ε 1) := by
      have hmap : Continuous (fun q : ℝ × ℝ => (q.2, q.1)) := by fun_prop
      have hmaps : MapsTo (fun q : ℝ × ℝ => (q.2, q.1))
          (Icc (-Real.pi) Real.pi ×ˢ Icc ε 1) (Icc ε 1 ×ˢ Icc (-Real.pi) Real.pi) := by
        intro q hq
        exact ⟨hq.2, hq.1⟩
      exact (Gfun_continuousOn_K f hC1 hε0).comp hmap.continuousOn hmaps
    have hK' : IsCompact (Icc (-Real.pi) Real.pi ×ˢ Icc ε 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hIntK' : IntegrableOn Gswap (Icc (-Real.pi) Real.pi ×ˢ Icc ε 1)
        (volume : Measure (ℝ × ℝ)) :=
      hGswap_cont.integrableOn_compact hK'
    exact hIntK'.mono_set (by
      intro q hq
      exact ⟨⟨le_of_lt hq.1.1, hq.1.2.le⟩, hq.2⟩)
  have hD2 : (∫ r in Icc ε 1, ∫ θ in Ioo (-Real.pi) Real.pi, Gfun f (r, θ))
      = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Icc ε 1, Gfun f (r, θ) := by
    calc
      (∫ r in Icc ε 1, ∫ θ in Ioo (-Real.pi) Real.pi, Gfun f (r, θ))
          = ∫ q in Sset ε, Gfun f q := hD1.symm
      _ = ∫ q in Ioo (-Real.pi) Real.pi ×ˢ Icc ε 1, Gswap q := by
            exact MeasureTheory.setIntegral_prod_swap (μ := (volume : Measure ℝ))
              (ν := (volume : Measure ℝ)) (s := Ioo (-Real.pi) Real.pi)
              (t := Icc ε 1) (f := Gswap)
      _ = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Icc ε 1, Gswap (θ, r) := by
            exact MeasureTheory.setIntegral_prod (μ := (volume : Measure ℝ))
              (ν := (volume : Measure ℝ)) (f := Gswap) hIntSwap
      _ = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Icc ε 1, Gfun f (r, θ) := by
            apply MeasureTheory.setIntegral_congr_fun (measurableSet_Ioo)
            intro θ _
            apply setIntegral_congr_fun measurableSet_Icc
            intro r _
            rfl
  -- E: 内层用微积分基本定理
  have hE : (∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Icc ε 1, Gfun f (r, θ))
      = ∫ θ in Ioo (-Real.pi) Real.pi, - f (ε * Real.cos θ, ε * Real.sin θ) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    intro θ _
    change (∫ r in Icc ε 1, Gfun f (r, θ)) = - f (ε * Real.cos θ, ε * Real.sin θ)
    rw [← interval_to_set_Icc (fun r => Gfun f (r, θ)) hε1]
    have hG_eq : (fun r => Gfun f (r, θ)) =
        (fun r => Real.cos θ * partialX f (r * Real.cos θ, r * Real.sin θ) +
          Real.sin θ * partialY f (r * Real.cos θ, r * Real.sin θ)) := by
      ext r; rfl
    rw [hG_eq]
    exact radial_FTOC f hC1 hbou hε0 hε1
  -- F: $\theta$ 的集合积分化为区间积分
  have hF : (∫ θ in Ioo (-Real.pi) Real.pi, - f (ε * Real.cos θ, ε * Real.sin θ))
      = - ∫ θ in (-Real.pi)..Real.pi, f (ε * Real.cos θ, ε * Real.sin θ) := by
    have hpi : (-Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
      ← intervalIntegral.integral_of_le hpi]
    rw [intervalIntegral.integral_neg]
  calc
    (∫ p in annulus ε, integrand f p) = ∫ q in Tset, Fq f ε q := hA
    _ = ∫ q in Sset ε, Fq f ε q := hTS
    _ = ∫ q in Sset ε, Gfun f q := hS_G
    _ = ∫ r in Icc ε 1, ∫ θ in Ioo (-Real.pi) Real.pi, Gfun f (r, θ) := hD1
    _ = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Icc ε 1, Gfun f (r, θ) := hD2
    _ = ∫ θ in Ioo (-Real.pi) Real.pi, - f (ε * Real.cos θ, ε * Real.sin θ) := hE
    _ = - ∫ θ in (-Real.pi)..Real.pi, f (ε * Real.cos θ, ε * Real.sin θ) := hF

private lemma tendsto_theta_integral (f : ℝ × ℝ → ℝ) (hC1 : C1OnNeighborhoodOfDisk f) :
    Tendsto (fun ε : ℝ => ∫ θ in (-Real.pi)..Real.pi,
        f (ε * Real.cos θ, ε * Real.sin θ))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi * f (0 : ℝ × ℝ))) := by
  obtain ⟨U, hUopen, hDsub, hC⟩ := hC1
  have hzeroD : (0 : ℝ × ℝ) ∈ D := by
    simp only [D, mem_ofPred_eq]; norm_num
  have hfcont : ContinuousOn f U := hC.continuousOn
  have hCAt0 : ContinuousAt f (0 : ℝ × ℝ) :=
    hfcont.continuousAt (hUopen.mem_nhds (hDsub hzeroD))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let C : ℝ := δ / (2 * (2 * Real.pi) + 1)
  have hCpos : 0 < C := by
    have hden : 0 < 2 * (2 * Real.pi) + 1 := by linarith [Real.pi_pos]
    exact div_pos hδ hden
  obtain ⟨η0, hη0pos, hη0⟩ := (Metric.continuousAt_iff.mp hCAt0) C hCpos
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hUopen 0 (hDsub hzeroD)
  let η : ℝ := min η0 r
  have hηpos : 0 < η := lt_min hη0pos hrpos
  have hη_le_η0 : η ≤ η0 := min_le_left _ _
  have hη_le_r : η ≤ r := min_le_right _ _
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < η := by
    refine mem_of_superset (Ioo_mem_nhdsGT hηpos) ?_
    intro ε hε
    exact ⟨hε.1, hε.2⟩
  filter_upwards [hev] with ε hε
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
      (uIcc (-Real.pi) Real.pi) U := by
    intro θ _
    apply hrsub
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    exact lt_of_le_of_lt (hpt_norm θ) (lt_of_lt_of_le hεlt hη_le_r)
  have hmapcont : Continuous (fun θ : ℝ => (ε * Real.cos θ, ε * Real.sin θ)) := by
    fun_prop
  have hcompcont : ContinuousOn (fun θ : ℝ => f (ε * Real.cos θ, ε * Real.sin θ))
      (uIcc (-Real.pi) Real.pi) :=
    hfcont.comp hmapcont.continuousOn hUX
  have hfint : IntervalIntegrable (fun θ : ℝ => f (ε * Real.cos θ, ε * Real.sin θ))
      volume (-Real.pi) Real.pi :=
    hcompcont.intervalIntegrable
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
  rw [Real.dist_eq, hdiff]
  rw [← Real.norm_eq_abs]
  exact lt_of_le_of_lt hnorm_int hdiff_lt

private lemma p8_main (f : ℝ × ℝ → ℝ) (hC1 : C1OnNeighborhoodOfDisk f)
    (hbou : ∀ p ∈ boundary, f p = 0) :
    Tendsto (fun ε : ℝ => ∫ p in annulus ε, integrand f p)
      (𝓝[>] (0 : ℝ)) (𝓝 (-2 * Real.pi * f (0, 0))) := by
  have hev_formula : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in annulus ε, integrand f p)
        = - ∫ θ in (-Real.pi)..Real.pi, f (ε * Real.cos θ, ε * Real.sin θ) := by
    refine mem_of_superset (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)) ?_
    intro ε hε
    exact polar_formula f hC1 hbou hε.1 hε.2.le
  have htend := (tendsto_theta_integral f hC1).neg
  have hz : (0 : ℝ × ℝ) = (0, 0) := by ext <;> simp
  have htarget : -(2 * Real.pi * f (0 : ℝ × ℝ)) = -2 * Real.pi * f (0, 0) := by
    rw [hz]
    ring
  rw [htarget] at htend
  have heq : (fun ε : ℝ => - ∫ θ in (-Real.pi)..Real.pi,
      f (ε * Real.cos θ, ε * Real.sin θ)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ => ∫ p in annulus ε, integrand f p) := by
    filter_upwards [hev_formula] with ε hε
    exact hε.symm
  exact htend.congr' heq

/-- 第 8 题：极限等于 $-2\pi f(0,0)$。 -/
theorem p8 : p8_stmt := by
  intro f hC1 hbou
  exact p8_main f hC1 hbou

end

end awesome_exams.ma102a.final.y2024_spring.p8
