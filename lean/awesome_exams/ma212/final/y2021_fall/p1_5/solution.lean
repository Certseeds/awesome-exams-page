module

public import awesome_exams.ma212.final.y2021_fall.p1_5.statement
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Probability.Independence.Integration
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.style.whitespace false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2021_fall.p1_5

open MeasureTheory ProbabilityTheory Real Filter Complex
open scoped Topology NNReal

public section

private lemma measure_eq_of_mgf_eq_Iio {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : ℝ} (hA : 0 < A)
    (hμ : ∀ t < A, Integrable (fun x : ℝ => Real.exp (t * x)) μ)
    (hν : ∀ t < A, Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (hmgf : Set.EqOn (mgf id μ) (mgf id ν) (Set.Iio A)) : μ = ν := by
  let S : Set ℂ := {z | z.re < A}
  have hinterμ : Set.Iio A ⊆ interior (integrableExpSet id μ) :=
    interior_maximal (fun t ht => by simpa [integrableExpSet] using hμ t ht) isOpen_Iio
  have hinterν : Set.Iio A ⊆ interior (integrableExpSet id ν) :=
    interior_maximal (fun t ht => by simpa [integrableExpSet] using hν t ht) isOpen_Iio
  have hF : AnalyticOnNhd ℂ (complexMGF id μ) S :=
    analyticOnNhd_complexMGF.mono (fun z hz => hinterμ hz)
  have hG : AnalyticOnNhd ℂ (complexMGF id ν) S :=
    analyticOnNhd_complexMGF.mono (fun z hz => hinterν hz)
  let z0 : ℝ := A - 1 / 2
  have hz0_lt : z0 < A := by dsimp [z0]; linarith
  let t : ℕ → ℝ := fun n => z0 - 1 / ((n : ℝ) + 1)
  have htdiff : ∀ n, z0 - t n = 1 / ((n : ℝ) + 1) := fun n => by dsimp [t]; ring
  have ht_ne_real : ∀ n, t n ≠ z0 := by
    intro n h
    have h1 : 1 / ((n : ℝ) + 1) = 0 := by
      have := htdiff n
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact (one_div_pos.mpr hpos).ne' h1
  have ht_tendsto_real : Tendsto t atTop (𝓝 z0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := (tendsto_const_nhds (x := z0)).sub h1
    simpa [t] using this
  have ht_tendsto_c : Tendsto (fun n : ℕ => (t n : ℂ)) atTop (𝓝 (z0 : ℂ)) := by
    rw [tendsto_ofReal_iff]
    exact ht_tendsto_real
  have ht_nhds : Tendsto (fun n : ℕ => (t n : ℂ)) atTop (𝓝[≠] (z0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact ht_tendsto_c
    · refine Filter.Eventually.of_forall (fun n => ?_)
      have hne := ht_ne_real n
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      exact hne (Complex.ofReal_injective h)
  have heq_seq : ∀ n, complexMGF id μ (t n : ℂ) = complexMGF id ν (t n : ℂ) := by
    intro n
    rw [complexMGF_ofReal, complexMGF_ofReal]
    have hle : t n ≤ z0 := by
      dsimp [t]
      have hpos : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith
    have htA : t n < A := lt_of_le_of_lt hle hz0_lt
    exact congrArg (fun r : ℝ => (r : ℂ)) (hmgf htA)
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (z0 : ℂ), complexMGF id μ z = complexMGF id ν z := by
    rw [frequently_iff_seq_forall]
    exact ⟨fun n => (t n : ℂ), ht_nhds, heq_seq⟩
  have hz0mem : (z0 : ℂ) ∈ S := by
    change ((z0 : ℂ)).re < A
    rw [Complex.ofReal_re]
    exact hz0_lt
  have heqS : Set.EqOn (complexMGF id μ) (complexMGF id ν) S :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hF hG
      ((convex_halfSpace_re_lt A).isPreconnected) hz0mem hfreq
  apply Measure.ext_of_charFun
  funext u
  have hmem : ((u : ℂ) * Complex.I) ∈ S := by
    change (((u : ℂ) * Complex.I)).re < A
    have hre : ((u : ℂ) * Complex.I).re = 0 := by simp
    rw [hre]
    exact hA
  have h := heqS hmem
  rw [complexMGF_id_mul_I, complexMGF_id_mul_I] at h
  exact h

private lemma gammaPDFReal_pos_support_eq (a r : ℝ) (x : ℝ) (hx : 0 < x) :
    gammaPDFReal a r x = r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) := by
  unfold gammaPDFReal
  rw [if_pos hx.le]

private lemma gammaMeasure_integral_exp (a r t : ℝ) (ha : 0 < a) (hr : 0 < r) (ht : t < r) :
    ∫ x : ℝ, Real.exp (t * x) ∂(gammaMeasure a r) = (r / (r - t)) ^ a := by
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
        (f := gammaPDF a r) ((measurable_gammaPDFReal a r).ennreal_ofReal)
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hnonneg : ∀ x : ℝ, 0 ≤ gammaPDFReal a r x :=
    fun x => gammaPDFReal_nonneg ha hr x
  have hpt : (fun x : ℝ => (gammaPDF a r x).toReal • Real.exp (t * x)) =
      fun x : ℝ => gammaPDFReal a r x * Real.exp (t * x) := by
    funext x
    rw [show gammaPDF a r x = ENNReal.ofReal (gammaPDFReal a r x) from rfl,
      ENNReal.toReal_ofReal (hnonneg x), smul_eq_mul]
  rw [hpt]
  have hae_ne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  have hsupp : (∫ x : ℝ, gammaPDFReal a r x * Real.exp (t * x)) =
      ∫ x in Set.Ioi (0 : ℝ), gammaPDFReal a r x * Real.exp (t * x) := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [hae_ne] with x hx hmem
    have hxle : x ≤ 0 := by
      by_contra h
      exact hmem (Set.mem_Ioi.mpr (lt_of_not_ge h))
    have hxlt : x < 0 := lt_of_le_of_ne hxle hx
    unfold gammaPDFReal
    rw [if_neg (not_le.mpr hxlt), zero_mul]
  rw [hsupp]
  have hcongr : (∫ x in Set.Ioi (0 : ℝ), gammaPDFReal a r x * Real.exp (t * x)) =
      ∫ x in Set.Ioi (0 : ℝ),
        r ^ a / Real.Gamma a * (x ^ (a - 1) * Real.exp (-((r - t) * x))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [gammaPDFReal_pos_support_eq a r x hx]
    calc
      r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) * Real.exp (t * x)
          = r ^ a / Real.Gamma a * x ^ (a - 1) * (Real.exp (-(r * x)) * Real.exp (t * x)) := by
            ring
      _ = r ^ a / Real.Gamma a * (x ^ (a - 1) * Real.exp (-((r - t) * x))) := by
            rw [← Real.exp_add]
            have hexp : -(r * x) + t * x = -((r - t) * x) := by ring
            rw [hexp]
            ring
  rw [hcongr]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha (by linarith : 0 < r - t)]
  have hG_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hrsub_ne : r - t ≠ 0 := by linarith
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hG_ne, hrsub_ne, hr_ne]
  rw [show r / (r - t) = r * (r - t)⁻¹ by field_simp]
  rw [Real.mul_rpow hr.le (inv_nonneg.mpr (by linarith : 0 ≤ r - t))]
  rw [one_div]

private lemma gamma_exp_integrable (a r t : ℝ) (ha : 0 < a) (hr : 0 < r) (ht : t < r) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (gammaMeasure a r) := by
  unfold gammaMeasure
  rw [integrable_withDensity_iff_integrable_smul'
    (f := gammaPDF a r) ((measurable_gammaPDFReal a r).ennreal_ofReal)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hpt : (fun x : ℝ => (gammaPDF a r x).toReal • Real.exp (t * x)) =
      fun x : ℝ => gammaPDFReal a r x * Real.exp (t * x) := by
    funext x
    rw [show gammaPDF a r x = ENNReal.ofReal (gammaPDFReal a r x) from rfl,
      ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), smul_eq_mul]
  rw [hpt]
  have hbase : IntegrableOn
      (fun x : ℝ => x ^ (a - 1) * Real.exp ((t - r) * x)) (Set.Ioi (0 : ℝ))
      (volume : Measure ℝ) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := a - 1) (b := r - t)
      (by linarith : (-1 : ℝ) < a - 1) one_pos (by linarith : 0 < r - t)
    simpa [Real.rpow_one] using h
  have hIoi_const : IntegrableOn
      (fun x : ℝ => r ^ a / Real.Gamma a * (x ^ (a - 1) * Real.exp ((t - r) * x)))
      (Set.Ioi (0 : ℝ)) (volume : Measure ℝ) :=
    hbase.const_mul (r ^ a / Real.Gamma a)
  have hIoi : IntegrableOn
      (fun x : ℝ => gammaPDFReal a r x * Real.exp (t * x))
      (Set.Ioi (0 : ℝ)) (volume : Measure ℝ) := by
    refine hIoi_const.congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp only
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    rw [gammaPDFReal_pos_support_eq a r x hxpos]
    have hexp : Real.exp ((t - r) * x) = Real.exp (-(r * x)) * Real.exp (t * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hIio : IntegrableOn
      (fun x : ℝ => gammaPDFReal a r x * Real.exp (t * x))
      (Set.Iio (0 : ℝ)) (volume : Measure ℝ) := by
    have hzero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Iio (0 : ℝ)) (volume : Measure ℝ) :=
      (integrable_zero ℝ ℝ (volume : Measure ℝ)).integrableOn
    refine hzero.congr_fun ?_ measurableSet_Iio
    intro x hx
    dsimp only
    have hxlt : x < 0 := Set.mem_Iio.mp hx
    unfold gammaPDFReal
    rw [if_neg (not_le.mpr hxlt), zero_mul]
  have hIic : IntegrableOn
      (fun x : ℝ => gammaPDFReal a r x * Real.exp (t * x))
      (Set.Iic (0 : ℝ)) (volume : Measure ℝ) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact hIio
  have h := hIic.union hIoi
  rw [Set.Iic_union_Ioi] at h
  exact integrableOn_univ.mp h

private lemma gaussianPDFReal_zero_one (x : ℝ) :
    gaussianPDFReal 0 1 x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2) := by
  unfold gaussianPDFReal
  norm_num

private lemma gaussian_square_mgf_integral (t : ℝ) (ht : t < 1 / 2) :
    (∫ x : ℝ, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1)) = (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by
  rw [integral_gaussianReal_eq_integral_smul (μ := (0 : ℝ)) (v := (1 : NNReal))
      (f := fun x : ℝ => Real.exp (t * x ^ 2)) (by norm_num)]
  have hpt : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2)) =
      fun x : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 - t) * x ^ 2) := by
    funext x
    rw [gaussianPDFReal_zero_one, smul_eq_mul, mul_assoc, ← Real.exp_add]
    have hexp : -(x ^ 2) / 2 + t * x ^ 2 = -(1 / 2 - t) * x ^ 2 := by ring
    rw [hexp]
  rw [hpt, integral_const_mul, integral_gaussian (1 / 2 - t)]
  have hpos : 0 < 1 / 2 - t := by linarith
  have hstep : (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi / (1 / 2 - t)) =
      Real.sqrt (1 / (1 - 2 * t)) := by
    have hL : 0 ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi / (1 / 2 - t)) := by
      positivity
    have hR : 0 ≤ Real.sqrt (1 / (1 - 2 * t)) := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hL hR).mp
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (div_nonneg Real.pi_pos.le hpos.le),
      Real.sq_sqrt (div_nonneg zero_le_one (by linarith : 0 ≤ 1 - 2 * t))]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsub : (1 / 2 - t) ≠ 0 := hpos.ne'
    have h1m : (1 - 2 * t) ≠ 0 := by linarith
    field_simp [hpi, hsub, h1m]
  rw [hstep, Real.sqrt_eq_rpow]
  rw [Real.div_rpow (by norm_num) (by linarith : 0 ≤ 1 - 2 * t) (1 / 2)]
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 - 2 * t) (1 / 2)]
  rw [Real.one_rpow, one_div, div_eq_mul_inv]

theorem chiSquare_of_stdNormal (n : ℕ) (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → ℝ) (hIndep : iIndepFun Z P)
    (hLaw : ∀ i : Fin n, HasLaw (Z i) (gaussianReal 0 1) P) :
    HasLaw (fun ω => ∑ i : Fin n, (Z i ω) ^ 2) (chiSquareMeasure n) P := by
  let Y : Fin n → Ω → ℝ := fun i ω => (Z i ω) ^ 2
  let S : Ω → ℝ := fun ω => ∑ i : Fin n, (Z i ω) ^ 2
  have hY_aemeas : ∀ i : Fin n, AEMeasurable (Y i) P := fun i => by
    simpa [Y] using (hLaw i).aemeasurable.pow_const 2
  have hS_meas : AEMeasurable S P := by
    have h := Finset.aemeasurable_sum Finset.univ (fun i _ => hY_aemeas i)
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp [S, Y, Finset.sum_apply]
  have hY_indep : iIndepFun Y P := by
    have h := hIndep.comp (fun (_ : Fin n) (x : ℝ) => x ^ 2) (fun _ => by fun_prop)
    simpa [Y, Function.comp_def] using h
  have hY_sq_mgf : ∀ (t : ℝ), t < 1 / 2 → ∀ i : Fin n,
      mgf (Y i) P t = (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by
    intro t ht i
    unfold mgf
    have hcomp : (∫ ω, Real.exp (t * Y i ω) ∂P) =
        ∫ x : ℝ, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) := by
      have h := (hLaw i).integral_comp (f := fun x : ℝ => Real.exp (t * x ^ 2))
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x ^ 2))
          (gaussianReal 0 1))
      simpa [Y, Function.comp_def] using h
    rw [hcomp]
    exact gaussian_square_mgf_integral t ht
  have hsum_fun : (∑ i : Fin n, Y i) = S := by
    funext ω
    simp [S, Y, Finset.sum_apply]
  have hSum_mgf : ∀ (t : ℝ), t < 1 / 2 →
      mgf S P t = (1 - 2 * t) ^ (-((n : ℝ) / 2)) := by
    intro t ht
    rw [← hsum_fun, iIndepFun.mgf_sum₀ hY_indep hY_aemeas Finset.univ (t := t)]
    have hprod : (∏ i ∈ Finset.univ, mgf (Y i) P t) =
        ∏ _i : Fin n, (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by
      apply Finset.prod_congr rfl
      intro i _
      exact hY_sq_mgf t ht i
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show ((1 - 2 * t) ^ (-(1 / 2 : ℝ))) ^ n =
        ((1 - 2 * t) ^ (-(1 / 2 : ℝ))) ^ (n : ℝ) by rw [Real.rpow_natCast]]
    rw [← Real.rpow_mul (by linarith : 0 ≤ 1 - 2 * t)]
    congr 1
    ring
  have hGamma_mgf : ∀ (t : ℝ), t < 1 / 2 →
      mgf id (gammaMeasure ((n : ℝ) / 2) (1 / 2)) t = (1 - 2 * t) ^ (-((n : ℝ) / 2)) := by
    intro t ht
    unfold mgf
    change (∫ x : ℝ, Real.exp (t * x) ∂gammaMeasure ((n : ℝ) / 2) (1 / 2)) =
      (1 - 2 * t) ^ (-((n : ℝ) / 2))
    rw [gammaMeasure_integral_exp ((n : ℝ) / 2) (1 / 2) t
      (by positivity) (by norm_num) (by linarith)]
    have hbase : (1 / 2 : ℝ) / (1 / 2 - t) = (1 - 2 * t)⁻¹ := by field_simp
    rw [hbase, Real.inv_rpow (by linarith : 0 ≤ 1 - 2 * t) ((n : ℝ) / 2),
      Real.rpow_neg (by linarith : 0 ≤ 1 - 2 * t) ((n : ℝ) / 2)]
  haveI : IsProbabilityMeasure (gammaMeasure ((n : ℝ) / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  have hμInt : ∀ t < (1 / 2 : ℝ), Integrable (fun x : ℝ => Real.exp (t * x)) (P.map S) := by
    intro t ht
    have hmgfpos : 0 < mgf S P t := by
      rw [hSum_mgf t ht]
      exact Real.rpow_pos_of_pos (by linarith : 0 < 1 - 2 * t) _
    haveI : NeZero P := ⟨IsProbabilityMeasure.ne_zero P⟩
    have hIntS : Integrable (fun ω => Real.exp (t * S ω)) P := (mgf_pos_iff).mp hmgfpos
    refine (integrable_map_measure (g := fun x : ℝ => Real.exp (t * x))
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) (P.map S))
      hS_meas).mpr ?_
    simpa [Function.comp_def] using hIntS
  have hνInt : ∀ t < (1 / 2 : ℝ),
      Integrable (fun x : ℝ => Real.exp (t * x)) (gammaMeasure ((n : ℝ) / 2) (1 / 2)) := by
    intro t ht
    exact gamma_exp_integrable ((n : ℝ) / 2) (1 / 2) t (by positivity) (by norm_num) (by linarith)
  have hmgf_eq : Set.EqOn (mgf id (P.map S)) (mgf id (gammaMeasure ((n : ℝ) / 2) (1 / 2)))
      (Set.Iio (1 / 2)) := by
    intro t ht
    rw [mgf_id_map hS_meas, hSum_mgf t ht, hGamma_mgf t ht]
  have hmap : P.map S = gammaMeasure ((n : ℝ) / 2) (1 / 2) :=
    measure_eq_of_mgf_eq_Iio (A := (1 / 2 : ℝ)) (by norm_num) hμInt hνInt hmgf_eq
  refine ⟨hS_meas, ?_⟩
  unfold chiSquareMeasure
  exact hmap

private lemma gammaMeasure_integral_pow (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(gammaMeasure a r) =
      Real.Gamma (a + (k : ℝ)) / (Real.Gamma a * r ^ (k : ℝ)) := by
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
        (f := gammaPDF a r) ((measurable_gammaPDFReal a r).ennreal_ofReal)
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hpt : (fun x : ℝ => (gammaPDF a r x).toReal • x ^ k) =
      fun x : ℝ => gammaPDFReal a r x * x ^ k := by
    funext x
    rw [show gammaPDF a r x = ENNReal.ofReal (gammaPDFReal a r x) from rfl,
      ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), smul_eq_mul]
  rw [hpt]
  have hae_ne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  have hsupp : (∫ x : ℝ, gammaPDFReal a r x * x ^ k) =
      ∫ x in Set.Ioi (0 : ℝ), gammaPDFReal a r x * x ^ k := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [hae_ne] with x hx hmem
    have hxle : x ≤ 0 := by
      by_contra h
      exact hmem (Set.mem_Ioi.mpr (lt_of_not_ge h))
    have hxlt : x < 0 := lt_of_le_of_ne hxle hx
    unfold gammaPDFReal
    rw [if_neg (not_le.mpr hxlt), zero_mul]
  rw [hsupp]
  have hcongr : (∫ x in Set.Ioi (0 : ℝ), gammaPDFReal a r x * x ^ k) =
      ∫ x in Set.Ioi (0 : ℝ),
        r ^ a / Real.Gamma a * (x ^ ((a + (k : ℝ)) - 1) * Real.exp (-(r * x))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    rw [gammaPDFReal_pos_support_eq a r x hxpos]
    have hpow : x ^ (a - 1) * x ^ k = x ^ ((a + (k : ℝ)) - 1) := by
      rw [← Real.rpow_natCast x k, ← Real.rpow_add hxpos]
      congr 1
      ring
    calc
      r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) * x ^ k
          = r ^ a / Real.Gamma a * ((x ^ (a - 1) * x ^ k) * Real.exp (-(r * x))) := by ring
      _ = r ^ a / Real.Gamma a * (x ^ ((a + (k : ℝ)) - 1) * Real.exp (-(r * x))) := by
            rw [hpow]
  rw [hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < a + (k : ℝ)) hr]
  have hG_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hra : r ^ (a + (k : ℝ)) = r ^ a * r ^ (k : ℝ) := Real.rpow_add hr a (k : ℝ)
  have hrapos : r ^ a ≠ 0 := (Real.rpow_pos_of_pos hr a).ne'
  have hrkpos : r ^ (k : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr (k : ℝ)).ne'
  rw [one_div, Real.inv_rpow hr.le, hra]
  field_simp [hG_ne, hrapos, hrkpos]

private lemma gammaMeasure_memLp_two (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    MemLp (id : ℝ → ℝ) 2 (gammaMeasure a r) := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  unfold gammaMeasure
  rw [integrable_withDensity_iff_integrable_smul'
    (f := gammaPDF a r) ((measurable_gammaPDFReal a r).ennreal_ofReal)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hpt : (fun x : ℝ => (gammaPDF a r x).toReal • (id x) ^ 2) =
      fun x : ℝ => gammaPDFReal a r x * x ^ 2 := by
    funext x
    rw [show gammaPDF a r x = ENNReal.ofReal (gammaPDFReal a r x) from rfl,
      ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), smul_eq_mul, id_eq]
  rw [hpt]
  have hbase : IntegrableOn
      (fun x : ℝ => x ^ (a + 1) * Real.exp (-(r * x))) (Set.Ioi (0 : ℝ))
      (volume : Measure ℝ) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := a + 1) (b := r)
      (by linarith : (-1 : ℝ) < a + 1) one_pos hr
    simpa [Real.rpow_one] using h
  have hIoi_const : IntegrableOn
      (fun x : ℝ => r ^ a / Real.Gamma a * (x ^ (a + 1) * Real.exp (-(r * x))))
      (Set.Ioi (0 : ℝ)) (volume : Measure ℝ) :=
    hbase.const_mul (r ^ a / Real.Gamma a)
  have hIoi : IntegrableOn (fun x : ℝ => gammaPDFReal a r x * x ^ 2)
      (Set.Ioi (0 : ℝ)) (volume : Measure ℝ) := by
    refine hIoi_const.congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp only
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    rw [gammaPDFReal_pos_support_eq a r x hxpos]
    have hpow : x ^ (a - 1) * x ^ 2 = x ^ (a + 1) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hxpos]
      congr 1
      push_cast
      ring
    calc
      r ^ a / Real.Gamma a * (x ^ (a + 1) * Real.exp (-(r * x)))
          = r ^ a / Real.Gamma a * ((x ^ (a - 1) * x ^ 2) * Real.exp (-(r * x))) := by
            rw [hpow]
      _ = r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) * x ^ 2 := by ring
  have hIio : IntegrableOn (fun x : ℝ => gammaPDFReal a r x * x ^ 2)
      (Set.Iio (0 : ℝ)) (volume : Measure ℝ) := by
    have hzero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Iio (0 : ℝ)) (volume : Measure ℝ) :=
      (integrable_zero ℝ ℝ (volume : Measure ℝ)).integrableOn
    refine hzero.congr_fun ?_ measurableSet_Iio
    intro x hx
    dsimp only
    unfold gammaPDFReal
    rw [if_neg (not_le.mpr (Set.mem_Iio.mp hx)), zero_mul]
  have hIic : IntegrableOn (fun x : ℝ => gammaPDFReal a r x * x ^ 2)
      (Set.Iic (0 : ℝ)) (volume : Measure ℝ) := by
    rwa [integrableOn_Iic_iff_integrableOn_Iio]
  have h := hIic.union hIoi
  rw [Set.Iic_union_Ioi] at h
  exact integrableOn_univ.mp h

private lemma chiSquare_integral_id (n : ℕ) (hn : 0 < n) :
    ∫ x : ℝ, x ∂(chiSquareMeasure n) = (n : ℝ) := by
  unfold chiSquareMeasure
  have ha : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have h := gammaMeasure_integral_pow ((n : ℝ) / 2) (1 / 2) ha (by norm_num) 1
  simp only [pow_one, Nat.cast_one, Real.rpow_one] at h
  rw [h, Real.Gamma_add_one ha.ne']
  have hG : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  field_simp [hG]

private lemma chiSquare_variance_id (n : ℕ) (hn : 0 < n) :
    variance (id : ℝ → ℝ) (chiSquareMeasure n) = 2 * (n : ℝ) := by
  have ha : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  haveI : IsProbabilityMeasure (chiSquareMeasure n) := by
    unfold chiSquareMeasure
    exact isProbabilityMeasure_gammaMeasure ha (by norm_num)
  have hmem : MemLp (id : ℝ → ℝ) 2 (chiSquareMeasure n) := by
    unfold chiSquareMeasure
    exact gammaMeasure_memLp_two ((n : ℝ) / 2) (1 / 2) ha (by norm_num)
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply, id_eq]
  rw [chiSquare_integral_id n hn]
  unfold chiSquareMeasure
  have h2 := gammaMeasure_integral_pow ((n : ℝ) / 2) (1 / 2) ha (by norm_num) 2
  rw [h2]
  have hG2 : Real.Gamma ((n : ℝ) / 2 + ((2 : ℕ) : ℝ)) =
      ((n : ℝ) / 2 + 1) * ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
    rw [show (n : ℝ) / 2 + ((2 : ℕ) : ℝ) = ((n : ℝ) / 2 + 1) + 1 by push_cast; ring]
    rw [Real.Gamma_add_one (by positivity), Real.Gamma_add_one ha.ne']
    ring
  have hr2 : ((1 : ℝ) / 2) ^ ((2 : ℕ) : ℝ) = 1 / 4 := by
    rw [Real.rpow_natCast]; norm_num
  have hG : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [hG2, hr2]
  field_simp [hG]
  ring

private lemma memLp_mul_two_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω => f ω * g ω) 2 P := by
  change MemLp (f * g) 2 P
  rw [memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)]
  have hf4 : Integrable (fun ω => (f ω) ^ 4) P := by
    have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h.congr (Eventually.of_forall fun ω => ?_)
    dsimp only
    have h4 : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by norm_num
    rw [Real.norm_eq_abs, h4, Real.rpow_natCast,
      show |f ω| ^ 4 = (|f ω| ^ 2) ^ 2 by ring, sq_abs]
    ring
  have hg4 : Integrable (fun ω => (g ω) ^ 4) P := by
    have h := hg.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h.congr (Eventually.of_forall fun ω => ?_)
    dsimp only
    have h4 : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by norm_num
    rw [Real.norm_eq_abs, h4, Real.rpow_natCast,
      show |g ω| ^ 4 = (|g ω| ^ 2) ^ 2 by ring, sq_abs]
    ring
  have hdom : Integrable (fun ω => (f ω) ^ 4 + (g ω) ^ 4) P := hf4.add hg4
  refine hdom.mono' ((hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).pow 2)
    (Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg (f ω * g ω))]
  nlinarith [sq_nonneg ((f ω) ^ 2 - (g ω) ^ 2)]

private lemma hasLaw_finsetSum_gaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (σ : ℝ)
    (X : Fin n → Ω → ℝ) (hIndep : iIndepFun X P)
    (hLaw : ∀ i : Fin n, HasLaw (X i) (gaussianReal 0 (normalVariance σ)) P)
    (s : Finset (Fin n)) :
    HasLaw (fun ω => ∑ i ∈ s, X i ω)
      (gaussianReal 0 (s.card • normalVariance σ)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨aemeasurable_const, ?_⟩
    simp [gaussianReal_zero_var]
  | @insert a s ha ih =>
    have hmeas : ∀ i : Fin n, AEMeasurable (X i) P := fun i => (hLaw i).aemeasurable
    have hind : IndepFun (X a) (fun ω => ∑ i ∈ s, X i ω) P := by
      have h := (hIndep.indepFun_finsetSum_of_notMem₀ hmeas ha).symm
      have hfun : (∑ i ∈ s, X i) = fun ω => ∑ i ∈ s, X i ω := by
        funext ω
        simp [Finset.sum_apply]
      simpa [hfun] using h
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind (hLaw a) ih
    have hsum_eq : (fun ω => ∑ i ∈ insert a s, X i ω) = X a + (fun ω => ∑ i ∈ s, X i ω) := by
      funext ω
      simp [Finset.sum_insert ha, Pi.add_apply]
    have hmeas_sum : AEMeasurable (fun ω => ∑ i ∈ insert a s, X i ω) P := by
      rw [hsum_eq]
      exact (hLaw a).aemeasurable.add ih.aemeasurable
    refine ⟨hmeas_sum, ?_⟩
    rw [hsum_eq, hadd, zero_add, Finset.card_insert_of_notMem ha, add_smul, one_smul, add_comm]

theorem p1_5 : p1_5_stmt := by
  intro n hn σ hσ Ω _ P hP X hIndep hLaw
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hnR_ne : (n : ℝ) ≠ 0 := hnR_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hσ2_ne : σ ^ 2 ≠ 0 := hσ2_pos.ne'
  -- Standardization Z_i = σ⁻¹ * X_i ~ N(0, 1)
  let Z : Fin n → Ω → ℝ := fun i ω => σ⁻¹ * X i ω
  have hZ_indep : iIndepFun Z P := by
    have h := hIndep.comp (fun (_ : Fin n) (x : ℝ) => σ⁻¹ * x) (fun _ => by fun_prop)
    simpa [Z, Function.comp_def] using h
  have hZ_law : ∀ i : Fin n, HasLaw (Z i) (gaussianReal 0 1) P := by
    intro i
    have h := gaussianReal_const_mul (hLaw i) σ⁻¹
    convert h using 2
    · ring
    · apply NNReal.eq
      change (1 : ℝ) = (σ⁻¹) ^ 2 * σ ^ 2
      field_simp [hσ_ne]
  have hC_div_eq : (fun ω => statC X ω / σ ^ 2) = fun ω => ∑ i : Fin n, (Z i ω) ^ 2 := by
    funext ω
    unfold statC
    dsimp [Z]
    have hterm : ∀ i : Fin n, (σ⁻¹ * X i ω) ^ 2 = (σ ^ 2)⁻¹ * (X i ω) ^ 2 := fun i => by ring
    simp_rw [hterm, ← Finset.mul_sum, div_eq_inv_mul]
  -- (1a) Pivot law: statC X / σ^2 ~ χ^2(n)
  have hC_pivot : HasLaw (fun ω => statC X ω / σ ^ 2) (chiSquareMeasure n) P := by
    rw [hC_div_eq]
    exact chiSquare_of_stdNormal n hn_pos P Z hZ_indep hZ_law
  -- (1b) Under H_0: σ^2 = 1, statC X ~ χ^2(n)
  have hC_H0 : σ ^ 2 = 1 → HasLaw (statC X) (chiSquareMeasure n) P := by
    intro h1
    simpa [h1] using hC_pivot
  -- (1c)-(1d) Unbiasedness and variance of estC X = statC X / n
  have hestC_eq : estC X = fun ω => (σ ^ 2 / (n : ℝ)) * (statC X ω / σ ^ 2) := by
    funext ω
    unfold estC
    field_simp [hσ2_ne, hnR_ne]
  haveI : IsProbabilityMeasure (chiSquareMeasure n) := by
    unfold chiSquareMeasure
    exact isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  have hC_div_memLp : MemLp (fun ω => statC X ω / σ ^ 2) 2 P :=
    hC_pivot.memLp (gammaMeasure_memLp_two ((n : ℝ) / 2) (1 / 2) (by positivity) (by norm_num))
  have hestC_memLp : MemLp (estC X) 2 P := by
    rw [hestC_eq]
    exact hC_div_memLp.const_mul (σ ^ 2 / (n : ℝ))
  have hestC_mean : (∫ ω, estC X ω ∂P) = σ ^ 2 := by
    rw [hestC_eq, integral_const_mul, hC_pivot.integral_eq, chiSquare_integral_id n hn_pos]
    field_simp [hnR_ne]
  have hestC_var : variance (estC X) P = 2 * σ ^ 4 / (n : ℝ) := by
    rw [hestC_eq, variance_const_mul, hC_pivot.variance_eq, chiSquare_variance_id n hn_pos]
    field_simp [hnR_ne]
  -- (2a) Sum-of-squares decomposition: statC = statB + n * Xbar^2
  have hdecomp : ∀ ω : Ω, statC X ω = statB X ω + (n : ℝ) * (sampleMean X ω) ^ 2 := by
    intro ω
    unfold statC statB sampleVariance
    have hsumX : (∑ i : Fin n, X i ω) = (n : ℝ) * sampleMean X ω := by
      unfold sampleMean
      field_simp [hnR_ne]
    have hcancel : ((n : ℝ) - 1) * ((∑ i : Fin n, (X i ω - sampleMean X ω) ^ 2) /
        ((n : ℝ) - 1)) = ∑ i : Fin n, (X i ω - sampleMean X ω) ^ 2 :=
      mul_div_cancel₀ _ hn1_ne
    rw [hcancel]
    have hexpand : (∑ i : Fin n, (X i ω - sampleMean X ω) ^ 2) =
        (∑ i : Fin n, (X i ω) ^ 2) - 2 * sampleMean X ω * (∑ i : Fin n, X i ω) +
          (n : ℝ) * (sampleMean X ω) ^ 2 := by
      calc
        (∑ i : Fin n, (X i ω - sampleMean X ω) ^ 2)
            = ∑ i : Fin n, ((X i ω) ^ 2 - 2 * sampleMean X ω * X i ω +
                (sampleMean X ω) ^ 2) := Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin n, (X i ω) ^ 2) - (∑ i : Fin n, 2 * sampleMean X ω * X i ω) +
              (∑ _i : Fin n, (sampleMean X ω) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ i : Fin n, (X i ω) ^ 2) - 2 * sampleMean X ω * (∑ i : Fin n, X i ω) +
              (n : ℝ) * (sampleMean X ω) ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
    rw [hexpand, hsumX]
    ring
  -- Moments of X_i and cross-term decomposition S^2 = estC - V
  have hX_mem4 : ∀ i : Fin n, MemLp (X i) 4 P := fun i =>
    (hLaw i).memLp (memLp_id_gaussianReal (μ := 0) (v := normalVariance σ) 4)
  have hX_mem2 : ∀ i : Fin n, MemLp (X i) 2 P := fun i =>
    (hLaw i).memLp (memLp_id_gaussianReal (μ := 0) (v := normalVariance σ) 2)
  have hX_aemeas : ∀ i : Fin n, AEMeasurable (X i) P := fun i => (hLaw i).aemeasurable
  have hX_mean : ∀ i : Fin n, (∫ ω, X i ω ∂P) = 0 := fun i => by
    rw [(hLaw i).integral_eq, integral_id_gaussianReal]
  have hX_sq_mean : ∀ i : Fin n, (∫ ω, (X i ω) ^ 2 ∂P) = σ ^ 2 := fun i => by
    have hv : variance (X i) P = σ ^ 2 := by
      rw [(hLaw i).variance_eq, variance_id_gaussianReal]
      rfl
    have h0 := variance_of_integral_eq_zero (μ := P) (X := X i) (hX_aemeas i) (hX_mean i)
    rw [← h0, hv]
  have hmul_mem2 : ∀ i j : Fin n, MemLp (fun ω => X i ω * X j ω) 2 P :=
    fun i j => memLp_mul_two_of_memLp_four (hX_mem4 i) (hX_mem4 j)
  have hmul_int : ∀ i j : Fin n, Integrable (fun ω => X i ω * X j ω) P :=
    fun i j => (hmul_mem2 i j).integrable one_le_two
  have hquad_int : ∀ a b c d : Fin n,
      Integrable (fun ω => (X a ω * X b ω) * (X c ω * X d ω)) P :=
    fun a b c d => (hmul_mem2 a b).integrable_mul (hmul_mem2 c d)
  have hmul_zero : ∀ {i j : Fin n}, i ≠ j → (∫ ω, X i ω * X j ω ∂P) = 0 := by
    intro i j hij
    have hind : IndepFun (X i) (X j) P := hIndep.indepFun hij
    rw [hind.integral_fun_mul_eq_mul_integral (hX_aemeas i).aestronglyMeasurable
      (hX_aemeas j).aestronglyMeasurable, hX_mean i, zero_mul]
  have hquad_zero : ∀ {m a b c : Fin n}, a ≠ m → b ≠ m → c ≠ m →
      (∫ ω, X m ω * (X a ω * X b ω * X c ω) ∂P) = 0 := by
    intro m a b c ha hb hc
    let S : Finset (Fin n) := {m}
    let T : Finset (Fin n) := Finset.univ.erase m
    have hdisj : Disjoint S T :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase m Finset.univ)
    have hfin := hIndep.indepFun_finset₀ S T hdisj hX_aemeas
    have hma : a ∈ T := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
    have hmb : b ∈ T := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
    have hmc : c ∈ T := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
    have hmm : m ∈ S := Finset.mem_singleton_self m
    have hφ : Measurable (fun f : S → ℝ => f (⟨m, hmm⟩ : S)) :=
      measurable_pi_apply (⟨m, hmm⟩ : S)
    have hψ : Measurable (fun g : T → ℝ =>
        g (⟨a, hma⟩ : T) * g (⟨b, hmb⟩ : T) * g (⟨c, hmc⟩ : T)) :=
      ((measurable_pi_apply (⟨a, hma⟩ : T)).mul (measurable_pi_apply (⟨b, hmb⟩ : T))).mul
        (measurable_pi_apply (⟨c, hmc⟩ : T))
    have hcomp := hfin.comp hφ hψ
    have hmeasR : AEStronglyMeasurable (fun ω => X a ω * X b ω * X c ω) P :=
      (((hX_aemeas a).aestronglyMeasurable.mul (hX_aemeas b).aestronglyMeasurable).mul
        (hX_aemeas c).aestronglyMeasurable)
    have hres := hcomp.integral_fun_mul_eq_mul_integral (hX_aemeas m).aestronglyMeasurable hmeasR
    simpa [Function.comp_def, hX_mean m] using hres
  have hquad_pair : ∀ {i j : Fin n}, i ≠ j →
      (∫ ω, (X i ω * X j ω) * (X i ω * X j ω) ∂P) = σ ^ 4 := by
    intro i j hij
    have hpt : (fun ω => (X i ω * X j ω) * (X i ω * X j ω)) =
        fun ω => (X i ω) ^ 2 * (X j ω) ^ 2 := by
      funext ω; ring
    rw [hpt]
    have hind : IndepFun (fun ω => (X i ω) ^ 2) (fun ω => (X j ω) ^ 2) P :=
      (hIndep.indepFun hij).comp (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2)
        (by fun_prop) (by fun_prop)
    rw [hind.integral_fun_mul_eq_mul_integral
      ((hX_aemeas i).pow_const 2).aestronglyMeasurable
      ((hX_aemeas j).pow_const 2).aestronglyMeasurable,
      hX_sq_mean i, hX_sq_mean j]
    ring
  -- Cross-term V
  let cV : ℝ := 1 / ((n : ℝ) * ((n : ℝ) - 1))
  let W : Ω → ℝ := fun ω => ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, X i ω * X j ω
  let V : Ω → ℝ := fun ω => cV * W ω
  have hS2_eq : sampleVariance X = fun ω => estC X ω - V ω := by
    funext ω
    have h1 := hdecomp ω
    have hsq_sum : (∑ i : Fin n, X i ω) ^ 2 =
        (∑ i : Fin n, (X i ω) ^ 2) + W ω := by
      rw [sq, Finset.sum_mul]
      calc
        (∑ i : Fin n, X i ω * ∑ j : Fin n, X j ω)
            = ∑ i : Fin n, ∑ j : Fin n, X i ω * X j ω :=
              Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ i : Fin n, (X i ω * X i ω + ∑ j ∈ Finset.univ.erase i, X i ω * X j ω) :=
              Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        _ = (∑ i : Fin n, (X i ω) ^ 2) + W ω := by
              rw [Finset.sum_add_distrib]
              congr 1
              exact Finset.sum_congr rfl fun i _ => by ring
    have hmean_sq : (n : ℝ) * (sampleMean X ω) ^ 2 =
        ((∑ i : Fin n, (X i ω) ^ 2) + W ω) / (n : ℝ) := by
      unfold sampleMean
      rw [div_pow, ← hsq_sum]
      field_simp [hnR_ne]
    have hB : statB X ω = ((n : ℝ) - 1) * sampleVariance X ω := rfl
    have hC : statC X ω = ∑ i : Fin n, (X i ω) ^ 2 := rfl
    have hE : estC X ω = statC X ω / (n : ℝ) := rfl
    dsimp [V, cV]
    rw [hB, hmean_sq, ← hC] at h1
    rw [hE]
    have hsolve : ((n : ℝ) - 1) * sampleVariance X ω =
        ((n : ℝ) - 1) * (statC X ω / (n : ℝ) - 1 / ((n : ℝ) * ((n : ℝ) - 1)) * W ω) := by
      field_simp [hnR_ne, hn1_ne] at h1 ⊢
      linarith
    exact mul_left_cancel₀ hn1_ne hsolve
  have hW_mem2 : MemLp W 2 P :=
    memLp_finsetSum Finset.univ fun i _ =>
      memLp_finsetSum (Finset.univ.erase i) fun j _ => hmul_mem2 i j
  have hV_mem2 : MemLp V 2 P := hW_mem2.const_mul cV
  have hW_mean : (∫ ω, W ω ∂P) = 0 := by
    dsimp [W]
    rw [integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum (Finset.univ.erase i) fun j _ => hmul_int i j]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_finsetSum (Finset.univ.erase i) fun j _ => hmul_int i j]
    apply Finset.sum_eq_zero
    intro j hj
    exact hmul_zero (Finset.mem_erase.mp hj).1.symm
  have hV_mean : (∫ ω, V ω ∂P) = 0 := by
    dsimp [V]
    rw [integral_const_mul, hW_mean, mul_zero]
  -- (2b) Unbiasedness of S^2
  have hS2_mean : (∫ ω, sampleVariance X ω ∂P) = σ ^ 2 := by
    rw [hS2_eq, integral_sub (hestC_memLp.integrable one_le_two) (hV_mem2.integrable one_le_two),
      hestC_mean, hV_mean, sub_zero]
  -- Uncorrelatedness: Cov(estC, V) = 0
  have hcov_zero : covariance (estC X) V P = 0 := by
    rw [covariance_eq_sub hestC_memLp hV_mem2, hV_mean, mul_zero, sub_zero]
    have hpt : (fun ω => estC X ω * V ω) =
        fun ω => (cV / (n : ℝ)) *
          ∑ k : Fin n, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (X k ω * X k ω) * (X i ω * X j ω) := by
      funext ω
      unfold estC statC
      dsimp [V, W]
      have h1 : (∑ k : Fin n, (X k ω) ^ 2) *
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, X i ω * X j ω) =
          ∑ k : Fin n, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (X k ω * X k ω) * (X i ω * X j ω) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [show (∑ k : Fin n, (X k ω) ^ 2) / (n : ℝ) *
          (cV * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, X i ω * X j ω) =
          (cV / (n : ℝ)) * ((∑ k : Fin n, (X k ω) ^ 2) *
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, X i ω * X j ω)) by ring, h1]
    simp only [Pi.mul_apply]
    rw [hpt, integral_const_mul]
    have hsum0 : (∫ ω, ∑ k : Fin n, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (X k ω * X k ω) * (X i ω * X j ω) ∂P) = 0 := by
      rw [integral_finsetSum Finset.univ fun k _ =>
        integrable_finsetSum Finset.univ fun i _ =>
          integrable_finsetSum (Finset.univ.erase i) fun j _ => hquad_int k k i j]
      apply Finset.sum_eq_zero
      intro k _
      rw [integral_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum (Finset.univ.erase i) fun j _ => hquad_int k k i j]
      apply Finset.sum_eq_zero
      intro i _
      rw [integral_finsetSum (Finset.univ.erase i) fun j _ => hquad_int k k i j]
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      by_cases hkj : k = j
      · have hre : (fun ω => (X k ω * X k ω) * (X i ω * X j ω)) =
            fun ω => X i ω * (X k ω * X k ω * X j ω) := by funext ω; ring
        rw [hre]
        exact hquad_zero (hkj ▸ hji) (hkj ▸ hji) hji
      · have hre : (fun ω => (X k ω * X k ω) * (X i ω * X j ω)) =
            fun ω => X j ω * (X k ω * X k ω * X i ω) := by funext ω; ring
        rw [hre]
        exact hquad_zero hkj hkj hji.symm
    rw [hsum0, mul_zero]
  -- Variance of V: E[W^2] = 2 * n * (n - 1) * σ^4
  have hW_sq : (∫ ω, (W ω) ^ 2 ∂P) = 2 * (n : ℝ) * ((n : ℝ) - 1) * σ ^ 4 := by
    have hpt : (fun ω => (W ω) ^ 2) =
        fun ω => ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k,
            (X i ω * X j ω) * (X k ω * X l ω) := by
      funext ω
      dsimp [W]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
    rw [hpt]
    rw [integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum (Finset.univ.erase i) fun j _ =>
        integrable_finsetSum Finset.univ fun k _ =>
          integrable_finsetSum (Finset.univ.erase k) fun l _ => hquad_int i j k l]
    have hinner : ∀ (i : Fin n) (j : Fin n), j ∈ Finset.univ.erase i →
        (∫ ω, ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k,
          (X i ω * X j ω) * (X k ω * X l ω) ∂P) = 2 * σ ^ 4 := by
      intro i j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [integral_finsetSum Finset.univ fun k _ =>
        integrable_finsetSum (Finset.univ.erase k) fun l _ => hquad_int i j k l]
      have hterm : ∀ k : Fin n,
          (∫ ω, ∑ l ∈ Finset.univ.erase k, (X i ω * X j ω) * (X k ω * X l ω) ∂P) =
            if k = i then σ ^ 4 else if k = j then σ ^ 4 else 0 := by
        intro k
        rw [integral_finsetSum (Finset.univ.erase k) fun l _ => hquad_int i j k l]
        by_cases hki : k = i
        · subst k
          rw [if_pos rfl]
          rw [Finset.sum_eq_single j]
          · exact hquad_pair hji.symm
          · intro l hl hlj
            have hli : l ≠ i := (Finset.mem_erase.mp hl).1
            have hre : (fun ω => (X i ω * X j ω) * (X i ω * X l ω)) =
                fun ω => X l ω * (X i ω * X i ω * X j ω) := by funext ω; ring
            rw [hre]
            exact hquad_zero hli.symm hli.symm hlj.symm
          · intro hnot; exact absurd hj hnot
        · rw [if_neg hki]
          by_cases hkj : k = j
          · subst k
            rw [if_pos rfl]
            rw [Finset.sum_eq_single i]
            · have hre : (fun ω => (X i ω * X j ω) * (X j ω * X i ω)) =
                  fun ω => (X i ω * X j ω) * (X i ω * X j ω) := by funext ω; ring
              rw [hre]
              exact hquad_pair hji.symm
            · intro l hl hli
              have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
              have hre : (fun ω => (X i ω * X j ω) * (X j ω * X l ω)) =
                  fun ω => X l ω * (X i ω * X j ω * X j ω) := by funext ω; ring
              rw [hre]
              exact hquad_zero hli.symm hlj.symm hlj.symm
            · intro hnot
              exact absurd (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) hnot
          · rw [if_neg hkj]
            apply Finset.sum_eq_zero
            intro l hl
            have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
            have hre : (fun ω => (X i ω * X j ω) * (X k ω * X l ω)) =
                fun ω => X k ω * (X i ω * X j ω * X l ω) := by funext ω; ring
            rw [hre]
            exact hquad_zero (Ne.symm hki) (Ne.symm hkj) hlk
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl]
      have hcongr : (∑ k ∈ Finset.univ.erase i,
          if k = i then σ ^ 4 else if k = j then σ ^ 4 else (0 : ℝ)) =
          ∑ k ∈ Finset.univ.erase i, if k = j then σ ^ 4 else (0 : ℝ) :=
        Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.mem_erase.mp hk).1]
      rw [hcongr, Finset.sum_ite_eq' (Finset.univ.erase i) j, if_pos hj]
      ring
    have houter : ∀ i : Fin n,
        (∫ ω, ∑ j ∈ Finset.univ.erase i,
          ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k,
            (X i ω * X j ω) * (X k ω * X l ω) ∂P) = ((n : ℝ) - 1) * (2 * σ ^ 4) := by
      intro i
      rw [integral_finsetSum (Finset.univ.erase i) fun j _ =>
        integrable_finsetSum Finset.univ fun k _ =>
          integrable_finsetSum (Finset.univ.erase k) fun l _ => hquad_int i j k l]
      rw [Finset.sum_congr rfl fun j hj => hinner i j hj, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [Finset.sum_congr rfl fun i _ => houter i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hV_var : variance V P = 2 * σ ^ 4 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h0 := variance_of_integral_eq_zero (μ := P) (X := V) hV_mem2.aemeasurable hV_mean
    rw [h0]
    have hsq : (fun ω => (V ω) ^ 2) = fun ω => cV ^ 2 * (W ω) ^ 2 := by
      funext ω; dsimp [V]; ring
    rw [hsq, integral_const_mul, hW_sq]
    dsimp [cV]
    field_simp [hnR_ne, hn1_ne]
  -- (2c) Variance of S^2
  have hS2_var : variance (sampleVariance X) P = 2 * σ ^ 4 / ((n : ℝ) - 1) := by
    rw [hS2_eq, variance_fun_sub hestC_memLp hV_mem2, hcov_zero, hestC_var, hV_var]
    field_simp [hnR_ne, hn1_ne]
    ring
  -- (2d) Strict efficiency comparison: Var(estC) < Var(S^2)
  have hvar_lt : variance (estC X) P < variance (sampleVariance X) P := by
    rw [hestC_var, hS2_var]
    exact div_lt_div_of_pos_left (by positivity : (0 : ℝ) < 2 * σ ^ 4) hn1_pos (by linarith)
  -- (3) Distractor (A): positive scale invariance
  have hA_scale : ∀ (c : ℝ), 0 < c → ∀ ω : Ω, statA (scaleSample c X) ω = statA X ω := by
    intro c hc ω
    have hmean_sc : sampleMean (scaleSample c X) ω = c * sampleMean X ω := by
      unfold sampleMean scaleSample
      rw [← Finset.mul_sum, mul_div_assoc]
    have hvar_sc : sampleVariance (scaleSample c X) ω = c ^ 2 * sampleVariance X ω := by
      unfold sampleVariance
      rw [hmean_sc]
      have hterm : ∀ i : Fin n, (scaleSample c X i ω - c * sampleMean X ω) ^ 2 =
          c ^ 2 * (X i ω - sampleMean X ω) ^ 2 := fun i => by
        dsimp [scaleSample]; ring
      simp_rw [hterm, ← Finset.mul_sum, mul_div_assoc]
    unfold statA
    rw [hmean_sc, hvar_sc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
      mul_div_mul_left _ _ hc.ne']
  -- (4) Distractor (D): statD X ~ N(0, σ^2), mean 0, symmetric around 0
  have hD_law : HasLaw (statD X) (gaussianReal 0 (normalVariance σ)) P := by
    have hsum := hasLaw_finsetSum_gaussian P σ X hIndep hLaw Finset.univ
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hcard] at hsum
    have hmul := gaussianReal_const_mul hsum (Real.sqrt (n : ℝ) / (n : ℝ))
    have hfun : (fun ω => (Real.sqrt (n : ℝ) / (n : ℝ)) * ∑ i : Fin n, X i ω) = statD X := by
      funext ω
      unfold statD sampleMean
      ring
    rw [← hfun]
    convert hmul using 2
    · ring
    · apply NNReal.eq
      simp only [nsmul_eq_mul]
      change σ ^ 2 = (Real.sqrt (n : ℝ) / (n : ℝ)) ^ 2 * ((n : ℝ) * σ ^ 2)
      rw [div_pow, Real.sq_sqrt hnR_pos.le]
      field_simp [hnR_ne]
  have hD_mean : (∫ ω, statD X ω ∂P) = 0 := by
    rw [hD_law.integral_eq, integral_id_gaussianReal]
  have hD_symm : HasLaw (fun ω => -statD X ω) (gaussianReal 0 (normalVariance σ)) P := by
    have h := gaussianReal_neg hD_law
    rw [neg_zero] at h
    exact h
  exact ⟨hC_pivot, hC_H0, hestC_mean, hestC_var, hdecomp, hS2_mean, hS2_var, hvar_lt,
    hA_scale, hD_law, hD_mean, hD_symm⟩

end

end awesome_exams.ma212.final.y2021_fall.p1_5
