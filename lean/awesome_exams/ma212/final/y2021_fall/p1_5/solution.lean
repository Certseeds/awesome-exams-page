module

public import awesome_exams.ma212.final.y2021_fall.p1_5.statement
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Separation.CompletelyRegular
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.style.whitespace false
set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option linter.style.longLine false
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
  let z0 : ℝ := A - 1/2
  have hz0_lt : z0 < A := by dsimp [z0]; linarith
  let t : ℕ → ℝ := fun n => z0 - 1/((n:ℝ)+1)
  have htdiff : ∀ n, z0 - t n = 1/((n:ℝ)+1) := fun n => by dsimp [t]; ring
  have ht_ne_real : ∀ n, t n ≠ z0 := by
    intro n h
    have h1 : 1/((n:ℝ)+1) = 0 := by
      have := htdiff n
      linarith
    have hpos : (0:ℝ) < (n:ℝ)+1 := by positivity
    exact (one_div_pos.mpr hpos).ne' h1
  have ht_tendsto_real : Tendsto t atTop (𝓝 z0) := by
    have h1 : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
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
      have hpos : 0 ≤ (1:ℝ)/((n:ℝ)+1) := by positivity
      linarith
    have htA : t n < A := lt_of_le_of_lt hle hz0_lt
    exact congrArg (fun r : ℝ => (r:ℂ)) (hmgf htA)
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

private lemma gammaPDFReal_pos_support_eq (a r : ℝ) (ha : 0 < a) (hr : 0 < r)
    (x : ℝ) (hx : 0 < x) :
    gammaPDFReal a r x = r^a / Real.Gamma a * x^(a-1) * Real.exp (-(r*x)) := by
  unfold gammaPDFReal
  rw [if_pos hx.le]

private lemma gammaMeasure_integral_exp (a r t : ℝ) (ha : 0 < a) (hr : 0 < r) (ht : t < r) :
    ∫ x : ℝ, Real.exp (t * x) ∂(gammaMeasure a r) =
      (r / (r - t)) ^ a := by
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
      ∫ x in Set.Ioi (0:ℝ), gammaPDFReal a r x * Real.exp (t * x) := by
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
        r^a / Real.Gamma a * (x^(a-1) * Real.exp (-((r-t) * x))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [gammaPDFReal_pos_support_eq a r ha hr x hx]
    calc
      r^a / Real.Gamma a * x^(a-1) * Real.exp (-(r*x)) * Real.exp (t*x)
          = r^a / Real.Gamma a * x^(a-1) * (Real.exp (-(r*x)) * Real.exp (t*x)) := by ring
      _ = r^a / Real.Gamma a * (x^(a-1) * Real.exp (-((r-t)*x))) := by
          rw [← Real.exp_add]
          have hexp : -(r*x) + t*x = -((r-t)*x) := by ring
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
      (fun x : ℝ => x^(a-1) * Real.exp ((t-r) * x)) (Set.Ioi (0:ℝ)) (volume : Measure ℝ) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1:ℝ)) (s := a-1) (b := r-t)
      (by linarith : (-1:ℝ) < a-1) one_pos (by linarith : 0 < r-t)
    simpa [Real.rpow_one] using h
  have hIoi_const : IntegrableOn
      (fun x : ℝ => r^a / Real.Gamma a * (x^(a-1) * Real.exp ((t-r) * x)))
      (Set.Ioi (0:ℝ)) (volume : Measure ℝ) :=
    hbase.const_mul (r^a / Real.Gamma a)
  have hIoi : IntegrableOn
      (fun x : ℝ => gammaPDFReal a r x * Real.exp (t * x))
      (Set.Ioi (0:ℝ)) (volume : Measure ℝ) := by
    refine hIoi_const.congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp only
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    rw [gammaPDFReal_pos_support_eq a r ha hr x hxpos]
    have hexp : Real.exp ((t-r) * x) = Real.exp (-(r*x)) * Real.exp (t*x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hIio : IntegrableOn
      (fun x : ℝ => gammaPDFReal a r x * Real.exp (t * x))
      (Set.Iio (0:ℝ)) (volume : Measure ℝ) := by
    have hzero : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Set.Iio (0:ℝ)) (volume : Measure ℝ) :=
      (integrable_zero ℝ ℝ (volume : Measure ℝ)).integrableOn
    refine hzero.congr_fun ?_ measurableSet_Iio
    intro x hx
    dsimp only
    have hxlt : x < 0 := Set.mem_Iio.mp hx
    unfold gammaPDFReal
    rw [if_neg (not_le.mpr hxlt), zero_mul]
  have hIic : IntegrableOn
      (fun x : ℝ => gammaPDFReal a r x * Real.exp (t * x))
      (Set.Iic (0:ℝ)) (volume : Measure ℝ) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact hIio
  have h := hIic.union hIoi
  rw [Set.Iic_union_Ioi] at h
  exact integrableOn_univ.mp h

private lemma gaussianPDFReal_zero_one (x : ℝ) :
    gaussianPDFReal 0 1 x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x^2)/2) := by
  unfold gaussianPDFReal
  norm_num

private lemma gaussian_square_mgf_integral (t : ℝ) (ht : t < 1/2) :
    (∫ x : ℝ, Real.exp (t * x^2) ∂(gaussianReal 0 1)) =
      (1 - 2*t)^(-(1/2:ℝ)) := by
  rw [integral_gaussianReal_eq_integral_smul (μ := (0:ℝ)) (v := (1:NNReal))
      (f := fun x : ℝ => Real.exp (t * x^2)) (by norm_num)]
  have hpt : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (t * x^2)) =
      fun x : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1/2 - t) * x^2) := by
    funext x
    rw [gaussianPDFReal_zero_one, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    have hexp : -(x^2)/2 + t * x^2 = -(1/2 - t) * x^2 := by ring
    rw [hexp]
  rw [hpt]
  rw [integral_const_mul, integral_gaussian (1/2 - t)]
  have hpos : 0 < 1/2 - t := by linarith
  have hstep : (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi / (1/2 - t)) =
      Real.sqrt (1 / (1 - 2*t)) := by
    have hL : 0 ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi / (1/2 - t)) := by positivity
    have hR : 0 ≤ Real.sqrt (1 / (1 - 2*t)) := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hL hR).mp
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (div_nonneg Real.pi_pos.le hpos.le), Real.sq_sqrt (div_nonneg zero_le_one (by linarith : 0 ≤ 1 - 2*t))]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsub : (1/2 - t) ≠ 0 := hpos.ne'
    have h1m : (1 - 2*t) ≠ 0 := by linarith
    field_simp [hpi, hsub, h1m]
  rw [hstep]
  rw [Real.sqrt_eq_rpow]
  rw [Real.div_rpow (by norm_num) (by linarith : 0 ≤ 1 - 2*t) (1/2)]
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 - 2*t) (1/2)]
  rw [Real.one_rpow, one_div, div_eq_mul_inv]

private lemma square_integrable_gaussian (t : ℝ) (ht : t < 1/2) :
    Integrable (fun x : ℝ => Real.exp (t * x^2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1:NNReal) ≠ 0)]
  rw [integrable_withDensity_iff_integrable_smul'
    (f := gaussianPDF 0 1) (measurable_gaussianPDF 0 1)
    (ae_of_all _ (fun _ => gaussianPDF_lt_top))]
  have hpt : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • Real.exp (t * x^2)) =
      fun x : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1/2 - t) * x^2) := by
    funext x
    rw [show gaussianPDF 0 1 x = ENNReal.ofReal (gaussianPDFReal 0 1 x) from rfl,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), smul_eq_mul]
    rw [gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add]
    have hexp : -(x^2)/2 + t * x^2 = -(1/2 - t) * x^2 := by ring
    rw [hexp]
  rw [hpt]
  have hint := integrable_exp_neg_mul_sq (b := 1/2 - t) (by linarith)
  exact hint.const_mul (1 / Real.sqrt (2 * Real.pi))

theorem p1_5 : p1_5_stmt := by
  intro n hn Ω _ P hP X hIndep hLaw
  let Y : Fin n → Ω → ℝ := fun i ω => (X i ω)^2
  let S : Ω → ℝ := fun ω => ∑ i : Fin n, (X i ω)^2
  have hY_aemeas : ∀ i : Fin n, AEMeasurable (Y i) P := fun i => by
    simpa [Y] using (hLaw i).aemeasurable.pow_const 2
  have hS_meas : AEMeasurable S P := by
    have h := Finset.aemeasurable_sum Finset.univ (fun i _ => hY_aemeas i)
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp [S, Y, Finset.sum_apply]
  have hY_indep : iIndepFun Y P := by
    have h := hIndep.comp (fun (_ : Fin n) (x : ℝ) => x^2) (fun _ => by fun_prop)
    simpa [Y, Function.comp_def] using h
  have hY_sq_mgf : ∀ (t : ℝ), t < 1/2 → ∀ i : Fin n,
      mgf (Y i) P t = (1 - 2*t)^(-(1/2:ℝ)) := by
    intro t ht i
    unfold mgf
    have hcomp : (∫ ω, Real.exp (t * Y i ω) ∂P) =
        ∫ x : ℝ, Real.exp (t * x^2) ∂(gaussianReal 0 1) := by
      have h := (hLaw i).integral_comp (f := fun x : ℝ => Real.exp (t * x^2))
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x^2))
          (gaussianReal 0 1))
      simpa [Y, Function.comp_def] using h
    rw [hcomp]
    exact gaussian_square_mgf_integral t ht
  have hsum_fun : (∑ i : Fin n, Y i) = S := by
    funext ω
    simp [S, Y, Finset.sum_apply]
  have hSum_mgf : ∀ (t : ℝ), t < 1/2 →
      mgf S P t = (1 - 2*t)^(-((n:ℝ)/2)) := by
    intro t ht
    rw [← hsum_fun]
    rw [iIndepFun.mgf_sum₀ hY_indep hY_aemeas Finset.univ (t := t)]
    have hprod : (∏ i ∈ Finset.univ, mgf (Y i) P t) =
        ∏ _i : Fin n, (1 - 2*t)^(-(1/2:ℝ)) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hY_sq_mgf t ht i
    rw [hprod]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show ((1 - 2*t)^(-(1/2:ℝ))) ^ n =
        ((1 - 2*t)^(-(1/2:ℝ))) ^ (n:ℝ) by rw [Real.rpow_natCast]]
    rw [← Real.rpow_mul (by linarith : 0 ≤ 1 - 2*t)]
    congr 1
    ring
  have hGamma_mgf : ∀ (t : ℝ), t < 1/2 →
      mgf id (gammaMeasure ((n:ℝ)/2) (1/2)) t = (1 - 2*t)^(-((n:ℝ)/2)) := by
    intro t ht
    unfold mgf
    change (∫ x : ℝ, Real.exp (t * x) ∂gammaMeasure ((n:ℝ)/2) (1/2)) =
      (1 - 2*t)^(-((n:ℝ)/2))
    rw [gammaMeasure_integral_exp ((n:ℝ)/2) (1/2) t (by positivity) (by norm_num) (by linarith)]
    have hbase : (1/2 : ℝ) / (1/2 - t) = (1 - 2*t)⁻¹ := by
      field_simp
    rw [hbase]
    rw [Real.inv_rpow (by linarith : 0 ≤ 1 - 2*t) ((n:ℝ)/2)]
    rw [Real.rpow_neg (by linarith : 0 ≤ 1 - 2*t) ((n:ℝ)/2)]
  haveI : IsProbabilityMeasure (gammaMeasure ((n:ℝ)/2) (1/2)) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  have hμInt : ∀ t < (1/2:ℝ), Integrable (fun x : ℝ => Real.exp (t * x)) (P.map S) := by
    intro t ht
    have hmgfpos : 0 < mgf S P t := by
      rw [hSum_mgf t ht]
      exact Real.rpow_pos_of_pos (by linarith : 0 < 1 - 2*t) _
    haveI : NeZero P := ⟨IsProbabilityMeasure.ne_zero P⟩
    have hIntS : Integrable (fun ω => Real.exp (t * S ω)) P := (mgf_pos_iff).mp hmgfpos
    refine (integrable_map_measure (g := fun x : ℝ => Real.exp (t * x))
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) (P.map S))
      hS_meas).mpr ?_
    simpa [Function.comp_def] using hIntS
  have hνInt : ∀ t < (1/2:ℝ),
      Integrable (fun x : ℝ => Real.exp (t * x)) (gammaMeasure ((n:ℝ)/2) (1/2)) := by
    intro t ht
    exact gamma_exp_integrable ((n:ℝ)/2) (1/2) t (by positivity) (by norm_num) (by linarith)
  have hmgf_eq : Set.EqOn (mgf id (P.map S)) (mgf id (gammaMeasure ((n:ℝ)/2) (1/2)))
      (Set.Iio (1/2)) := by
    intro t ht
    rw [mgf_id_map hS_meas]
    rw [hSum_mgf t ht, hGamma_mgf t ht]
  have hmap : P.map S = gammaMeasure ((n:ℝ)/2) (1/2) :=
    measure_eq_of_mgf_eq_Iio (A := (1/2:ℝ)) (by norm_num) hμInt hνInt hmgf_eq
  refine ⟨hS_meas, ?_⟩
  unfold chiSquareMeasure
  exact hmap


end

end awesome_exams.ma212.final.y2021_fall.p1_5
