module

public import awesome_exams.ma212.final.y2023_spring.p3_5.statement
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.RealSqrt
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.style.longLine false
set_option linter.unusedTactic false
set_option linter.style.show false
set_option linter.deprecated false

open MeasureTheory ProbabilityTheory Real Complex WithLp Function Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace awesome_exams.ma212.final.y2023_spring.p3_5

public section

private lemma integrable_finset_sum_mills {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      have hfs : Integrable (fun ω => ∑ i ∈ s, f i ω) P :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hadd := hfa.add hfs
      have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) =
          fun ω => f a ω + ∑ i ∈ s, f i ω := by
        ext ω
        rw [Finset.sum_insert ha]
      rw [hfun]
      exact hadd

private lemma integral_finset_sum_mills {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      have hfs : Integrable (fun ω => ∑ i ∈ s, f i ω) P :=
        integrable_finset_sum_mills s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) =
          fun ω => f a ω + ∑ i ∈ s, f i ω := by
        ext ω
        rw [Finset.sum_insert ha]
      rw [hfun, integral_add hfa hfs,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]




private lemma integral_withDensity_real (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfm : Measurable f) (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂(volume.withDensity (fun x => ENNReal.ofReal (f x))) =
      ∫ x : ℝ, f x * g x := by
  rw [integral_withDensity_eq_integral_toReal_smul]
  · have htoReal : ∀ x : ℝ, (ENNReal.ofReal (f x)).toReal = f x :=
      fun x => ENNReal.toReal_ofReal (hf x)
    simp_rw [htoReal, smul_eq_mul]
  · exact Measurable.ennreal_ofReal hfm
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

private lemma gaussianReal01_eq :
    gaussianReal 0 1 = volume.withDensity
      (fun x : ℝ => ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)]
  rfl

private lemma gaussianPDFReal01_eq (x : ℝ) :
    gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]

private lemma sqrt_mgf_const {t : ℝ} (ht : t < 1 / 2) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1 / 2 - t)) =
      (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by
  have hbase : 0 < 1 - 2 * t := by linarith
  have hden : 0 < 1 / 2 - t := by linarith
  have hL : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1 / 2 - t)) := by positivity
  have hR : 0 ≤ (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by positivity
  refine (sq_eq_sq₀ hL hR).mp ?_
  have hsq : ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1 / 2 - t))) ^ 2
      = ((Real.sqrt (2 * Real.pi)) ^ 2)⁻¹ * (Real.pi / (1 / 2 - t)) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [hsq]
  have hsq2 : ((1 - 2 * t) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 - 2 * t) ^ (-1 : ℝ) := by
    rw [← Real.rpow_mul_natCast (le_of_lt hbase)]
    congr 1
    norm_num
  rw [hsq2, Real.rpow_neg_one]
  have hs2 : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := by
    exact Real.sq_sqrt (by positivity)
  rw [hs2]
  field_simp [Real.pi_ne_zero, hbase.ne', hden.ne']

private lemma gaussian_sq_mgf {t : ℝ} (ht : t < 1 / 2) :
    ∫ x : ℝ, Real.exp (t * x ^ 2) ∂gaussianReal 0 1 =
      (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by
  have hb : 0 < 1 / 2 - t := by linarith
  have hmeas : Measurable (gaussianPDFReal 0 1) := measurable_gaussianPDFReal 0 1
  have hnonneg : ∀ x : ℝ, 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1
  rw [gaussianReal01_eq, integral_withDensity_real (gaussianPDFReal 0 1) hnonneg hmeas
    (fun x : ℝ => Real.exp (t * x ^ 2))]
  have hfun : (fun x : ℝ => gaussianPDFReal 0 1 x * Real.exp (t * x ^ 2)) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
    ext x
    rw [gaussianPDFReal01_eq x, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun, integral_const_mul, integral_gaussian (1 / 2 - t)]
  exact sqrt_mgf_const ht

private lemma gamma_mgf (a r t : ℝ) (ha : 0 < a) (hr : 0 < r) (ht : t < r) :
    mgf id (gammaMeasure a r) t = (r / (r - t)) ^ a := by
  have hrt : 0 < r - t := by linarith
  have hmeas : Measurable (gammaPDFReal a r) := measurable_gammaPDFReal a r
  have hnonneg : ∀ x : ℝ, 0 ≤ gammaPDFReal a r x := gammaPDFReal_nonneg ha hr
  have hdensity : gammaMeasure a r = volume.withDensity
      (fun x : ℝ => ENNReal.ofReal (gammaPDFReal a r x)) := by
    unfold gammaMeasure gammaPDF
    rfl
  rw [mgf]
  change ∫ x : ℝ, Real.exp (t * x) ∂(gammaMeasure a r) = (r / (r - t)) ^ a
  rw [hdensity, integral_withDensity_real (gammaPDFReal a r) hnonneg hmeas
    (fun x : ℝ => Real.exp (t * x))]
  have hfun : (fun x : ℝ => gammaPDFReal a r x * Real.exp (t * x)) =
      (Set.Ici (0 : ℝ)).indicator
        (fun x : ℝ => (r ^ a / Real.Gamma a) * (x ^ (a - 1) * Real.exp (-((r - t) * x)))) := by
    ext x
    unfold gammaPDFReal
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, Set.indicator_of_mem hx,
        mul_assoc (r ^ a / Real.Gamma a * x ^ (a - 1))
          (Real.exp (-(r * x))) (Real.exp (t * x)), ← Real.exp_add]
      have hexp : -(r * x) + t * x = -((r - t) * x) := by ring
      rw [hexp]
      ring
    · rw [ite_eq_right hx, Set.indicator_of_notMem (by simpa using hx), zero_mul]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hrt]
  have hgamma : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [Real.div_rpow hr.le hrt.le a, Real.div_rpow zero_le_one hrt.le a, Real.one_rpow]
  field_simp [hgamma, hrt.ne']

private lemma ext_of_mgf_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : mgf id μ = mgf id ν) (hμ : 0 ∈ interior (integrableExpSet id μ)) :
    μ = ν := by
  apply Measure.ext_of_charFun
  ext t
  have hcomplex : complexMGF id μ ((t : ℂ) * I) = complexMGF id ν ((t : ℂ) * I) := by
    refine eqOn_complexMGF_of_mgf (X := id) (Y := id) (μ := μ) (μ' := ν) h ?_
    have hz : ((t : ℂ) * I).re = 0 := by simp
    show ((t : ℂ) * I).re ∈ interior (integrableExpSet id μ)
    rwa [hz]
  rw [← complexMGF_id_mul_I (μ := μ) t, ← complexMGF_id_mul_I (μ := ν) t]
  exact hcomplex

private instance chiSquareMeasure35_15_prob : IsProbabilityMeasure (chiSquareMeasure35 15) := by
  unfold chiSquareMeasure35
  exact isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

private lemma chiSquare15_mgf {t : ℝ} (ht : t < 1 / 2) :
    mgf id (chiSquareMeasure35 15) t = (1 - 2 * t) ^ (-(15 / 2 : ℝ)) := by
  unfold chiSquareMeasure35
  rw [gamma_mgf (15 / 2) (1 / 2) t (by norm_num) (by norm_num) (by simpa using ht)]
  have hbase : 0 < 1 - 2 * t := by linarith
  have hden : (1 / 2 : ℝ) - t ≠ 0 := by linarith
  have hratio : (1 / 2 : ℝ) / (1 / 2 - t) = (1 - 2 * t)⁻¹ := by
    field_simp [hden]
  rw [hratio, Real.inv_rpow hbase.le, ← Real.rpow_neg hbase.le]

private lemma measure_eq_of_mgf_eq_on_Iio {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ t : ℝ, t < 1 / 2 → mgf id μ t = mgf id ν t)
    (hμ : Set.Iio (1 / 2 : ℝ) ⊆ interior (integrableExpSet id μ))
    (hν : Set.Iio (1 / 2 : ℝ) ⊆ interior (integrableExpSet id ν)) :
    μ = ν := by
  let U : Set ℂ := {z | z.re < 1 / 2}
  have hUsubμ : U ⊆ {z : ℂ | z.re ∈ interior (integrableExpSet id μ)} := by
    intro z hz
    exact hμ hz
  have hUsubν : U ⊆ {z : ℂ | z.re ∈ interior (integrableExpSet id ν)} := by
    intro z hz
    exact hν hz
  have hanμ : AnalyticOnNhd ℂ (complexMGF id μ) U :=
    (analyticOnNhd_complexMGF (X := id) (μ := μ)).mono hUsubμ
  have hanν : AnalyticOnNhd ℂ (complexMGF id ν) U :=
    (analyticOnNhd_complexMGF (X := id) (μ := ν)).mono hUsubν
  have hUconn : IsPreconnected U := (convex_halfSpace_re_lt (1 / 2 : ℝ)).isPreconnected
  have h0U : (0 : ℂ) ∈ U := by norm_num [U]
  have hclosure : (0 : ℂ) ∈ closure ({z : ℂ | complexMGF id μ z = complexMGF id ν z} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (ε / 2) (1 / 4)
    have htpos : 0 < t := by
      have : 0 < min (ε / 2) (1 / 4) := lt_min (half_pos hε) (by norm_num)
      simpa [t] using this
    have htlt : t < 1 / 2 := by
      have := min_le_right (ε / 2) (1 / 4)
      have ht4 : t ≤ 1 / 4 := this
      linarith
    have hteps : t < ε := by
      have := min_le_left (ε / 2) (1 / 4)
      have ht : t ≤ ε / 2 := this
      linarith
    refine ⟨(t : ℂ), ?_, ?_⟩
    · have heq : complexMGF id μ (t : ℂ) = complexMGF id ν (t : ℂ) := by
        rw [complexMGF_ofReal, complexMGF_ofReal]
        rw [h t htlt]
      refine ⟨heq, ?_⟩
      intro hzero
      have ht0 : t = 0 := Complex.ofReal_eq_zero.mp hzero
      linarith
    · rw [dist_eq_norm, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
      exact hteps
  have heqU : Set.EqOn (complexMGF id μ) (complexMGF id ν) U :=
    AnalyticOnNhd.eqOn_of_preconnected_of_mem_closure hanμ hanν hUconn h0U hclosure
  apply Measure.ext_of_charFun
  ext t
  rw [← complexMGF_id_mul_I (μ := μ) t, ← complexMGF_id_mul_I (μ := ν) t]
  apply heqU
  show ((t : ℂ) * I).re < 1 / 2
  simp

private lemma hasLaw_sum_sq_gauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : Fin 15 → Ω → ℝ)
    (hDlaw : ∀ i : Fin 15, HasLaw (D i) (gaussianReal 0 1) P)
    (hDindep : iIndepFun D P) :
    HasLaw (fun ω : Ω => ∑ i : Fin 15, (D i ω) ^ 2)
      (chiSquareMeasure35 15) P := by
  let T : Ω → ℝ := fun ω => ∑ i : Fin 15, (D i ω) ^ 2
  have hTmeas : AEMeasurable T P := by
    have h := Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin 15))
      (fun i _ => (hDlaw i).aemeasurable.pow_const 2)
    simpa [T] using h
  have hTmgf : ∀ t : ℝ, t < 1 / 2 → mgf T P t = (1 - 2 * t) ^ (-(15 / 2 : ℝ)) := by
    intro t ht
    rw [mgf]
    have hfun : (fun ω : Ω => Real.exp (t * T ω)) =
        fun ω : Ω => ∏ i : Fin 15, Real.exp (t * (D i ω) ^ 2) := by
      ext ω
      change Real.exp (t * (∑ i : Fin 15, (D i ω) ^ 2)) =
        ∏ i : Fin 15, Real.exp (t * (D i ω) ^ 2)
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
    rw [hfun]
    rw [hDindep.integral_fun_prod_comp
      (f := fun (_ : Fin 15) (x : ℝ) => Real.exp (t * x ^ 2))
      (fun i => (hDlaw i).aemeasurable) ?_]
    · have hIntEq : ∀ i : Fin 15,
          ∫ ω : Ω, Real.exp (t * (D i ω) ^ 2) ∂P =
            ∫ x : ℝ, Real.exp (t * x ^ 2) ∂gaussianReal 0 1 := by
        intro i
        exact (hDlaw i).integral_comp (f := fun x : ℝ => Real.exp (t * x ^ 2))
          (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x ^ 2))
            (gaussianReal 0 1))
      simp_rw [hIntEq]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [gaussian_sq_mgf ht]
      have hbase : 0 < 1 - 2 * t := by linarith
      rw [← Real.rpow_mul_natCast (le_of_lt hbase) (-(1 / 2 : ℝ)) 15]
      congr 1
      norm_num
    · intro i
      exact (by fun_prop : AEStronglyMeasurable
        (fun x : ℝ => Real.exp (t * x ^ 2)) (P.map (D i)))
  have hsubT : Set.Iio (1 / 2 : ℝ) ⊆ integrableExpSet id (P.map T) := by
    intro t ht
    have ht' : t < 1 / 2 := ht
    have hpos : 0 < mgf id (P.map T) t := by
      rw [mgf_id_map hTmeas, hTmgf t ht']
      exact Real.rpow_pos_of_pos (by linarith) _
    simpa [integrableExpSet] using
      (mgf_pos_iff (X := id) (μ := P.map T) (t := t)).mp hpos
  have hsubChi : Set.Iio (1 / 2 : ℝ) ⊆
      integrableExpSet id (chiSquareMeasure35 15) := by
    intro t ht
    have ht' : t < 1 / 2 := ht
    have hpos : 0 < mgf id (chiSquareMeasure35 15) t := by
      rw [chiSquare15_mgf ht']
      exact Real.rpow_pos_of_pos (by linarith) _
    simpa [integrableExpSet] using
      (mgf_pos_iff (X := id) (μ := chiSquareMeasure35 15) (t := t)).mp hpos
  have hmap : P.map T = chiSquareMeasure35 15 := by
    apply measure_eq_of_mgf_eq_on_Iio
    · intro t ht
      rw [mgf_id_map hTmeas, hTmgf t ht, chiSquare15_mgf ht]
    · exact interior_maximal hsubT isOpen_Iio
    · exact interior_maximal hsubChi isOpen_Iio
  exact ⟨hTmeas, hmap⟩

private noncomputable def u0_35 : EuclideanSpace ℝ (Fin 16) :=
  toLp 2 (fun _ : Fin 16 => (1 / 4 : ℝ))

private lemma u0_35_norm_sq : ‖u0_35‖ ^ 2 = 1 := by
  unfold u0_35
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.toLp_apply]
  norm_num

private lemma u0_35_inner_toLp (y : Fin 16 → ℝ) :
    ⟪u0_35, toLp 2 y⟫ = (1 / 4 : ℝ) * ∑ i : Fin 16, y i := by
  unfold u0_35
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [star_trivial, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma exists_basis_u0_35 :
    ∃ b : OrthonormalBasis (Fin 16) ℝ (EuclideanSpace ℝ (Fin 16)), b 0 = u0_35 := by
  let s : Set (Fin 16) := {0}
  let v : Fin 16 → EuclideanSpace ℝ (Fin 16) := fun _ => u0_35
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := by
      apply Subtype.ext
      have hi : (i : Fin 16) = 0 :=
        Set.mem_singleton_iff.mp (show (i : Fin 16) ∈ ({0} : Set (Fin 16)) from i.2)
      have hj : (j : Fin 16) = 0 :=
        Set.mem_singleton_iff.mp (show (j : Fin 16) ∈ ({0} : Set (Fin 16)) from j.2)
      rw [hi, hj]
    subst hij
    simp [v, real_inner_self_eq_norm_sq, u0_35_norm_sq]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 16)) (ι := Fin 16)
    (v := v) (s := s) (by simp) hv
  refine ⟨b, ?_⟩
  have hb0 := hb (0 : Fin 16) (by simp [s])
  simpa [v] using hb0

private lemma gaussianReal_std_affine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ σ : ℝ} (hσ : 0 < σ) {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal μ (Real.toNNReal (σ ^ 2))) P) :
    HasLaw (fun ω : Ω => (X ω - μ) / σ) (gaussianReal 0 1) P := by
  have h0 := gaussianReal_sub_const (P := P) hX μ
  have h1 := gaussianReal_div_const (P := P) h0 σ
  convert h1 using 1
  rw [gaussianReal_ext_iff]
  constructor
  · simp
  · apply NNReal.coe_injective
    rw [NNReal.coe_div, NNReal.coe_one]
    have hv : (Real.toNNReal (σ ^ 2) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
    rw [hv]
    simp only [NNReal.coe_mk]
    field_simp [hσ.ne']

private lemma hasLaw_sampleVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (μ σ : ℝ) (hσ : 0 < σ) (X : Fin 16 → Ω → ℝ)
    (hLawX : ∀ i : Fin 16, HasLaw (X i) (gaussianReal μ (Real.toNNReal (σ ^ 2))) P)
    (hIndepX : iIndepFun X P) :
    HasLaw (fun ω : Ω => toLp 2 (fun i : Fin 16 => (X i ω - μ) / σ))
      (stdGaussian (EuclideanSpace ℝ (Fin 16))) P := by
  have hLawY : ∀ i : Fin 16,
      HasLaw (fun ω : Ω => (X i ω - μ) / σ) (gaussianReal 0 1) P :=
    fun i => gaussianReal_std_affine hσ (hLawX i)
  have hIndepY : iIndepFun (fun i : Fin 16 => fun ω : Ω => (X i ω - μ) / σ) P :=
    hIndepX.comp (fun _ : Fin 16 => fun x : ℝ => (x - μ) / σ) (by intro i; fun_prop)
  have hYcoord : HasLaw (fun ω : Ω => fun i : Fin 16 => (X i ω - μ) / σ)
      (Measure.pi fun _ : Fin 16 => gaussianReal 0 1) P :=
    hIndepY.hasLaw_pi hLawY
  have hToLp : HasLaw (fun (x : Fin 16 → ℝ) => toLp 2 x)
      (stdGaussian (EuclideanSpace ℝ (Fin 16)))
      (Measure.pi fun _ : Fin 16 => gaussianReal 0 1) := by
    refine ⟨?_, ?_⟩
    · exact (by fun_prop : Measurable fun x : Fin 16 → ℝ =>
        (toLp 2 x : EuclideanSpace ℝ (Fin 16))).aemeasurable
    · exact map_pi_eq_stdGaussian
  exact hToLp.comp hYcoord

private lemma hasLaw_coords_stdGaussian :
    HasLaw (fun z : EuclideanSpace ℝ (Fin 16) => fun i : Fin 16 => z i)
      (Measure.pi fun _ : Fin 16 => gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin 16))) := by
  have hcoordmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 16) => fun i : Fin 16 => z i) := by
    fun_prop
  refine ⟨hcoordmeas.aemeasurable, ?_⟩
  rw [← map_pi_eq_stdGaussian]
  rw [Measure.map_map (g := fun z : EuclideanSpace ℝ (Fin 16) => fun i : Fin 16 => z i)
    (f := fun x : Fin 16 → ℝ => (toLp 2 x : EuclideanSpace ℝ (Fin 16)))
    hcoordmeas (WithLp.measurable_toLp 2 (Fin 16 → ℝ))]
  have hcomp : (fun z : EuclideanSpace ℝ (Fin 16) => fun i : Fin 16 => z i) ∘
      (fun x : Fin 16 → ℝ => toLp 2 x) = id := by
    ext x i
    rfl
  rw [hcomp, Measure.map_id]

private lemma hasLaw_basis_coords (b : OrthonormalBasis (Fin 16) ℝ (EuclideanSpace ℝ (Fin 16)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → EuclideanSpace ℝ (Fin 16))
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin 16))) P) :
    HasLaw (fun ω : Ω => fun i : Fin 16 => b.repr (Z ω) i)
      (Measure.pi fun _ : Fin 16 => gaussianReal 0 1) P := by
  have hB : HasLaw b.repr (stdGaussian (EuclideanSpace ℝ (Fin 16)))
      (stdGaussian (EuclideanSpace ℝ (Fin 16))) := by
    refine ⟨b.repr.continuous.measurable.aemeasurable, ?_⟩
    exact stdGaussian_map b.repr
  exact hasLaw_coords_stdGaussian.comp (hB.comp hZ)

private lemma sum_sq_repr_eq_norm_sq
    (b : OrthonormalBasis (Fin 16) ℝ (EuclideanSpace ℝ (Fin 16)))
    (x : EuclideanSpace ℝ (Fin 16)) :
    ∑ i : Fin 16, (b.repr x i) ^ 2 = ‖x‖ ^ 2 := by
  rw [← OrthonormalBasis.sum_sq_inner_right b x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [OrthonormalBasis.repr_apply_apply]

private lemma repr_zero_toLp
    (b : OrthonormalBasis (Fin 16) ℝ (EuclideanSpace ℝ (Fin 16))) (hb0 : b 0 = u0_35)
    (y : Fin 16 → ℝ) :
    b.repr (toLp 2 y) 0 = (1 / 4 : ℝ) * ∑ i : Fin 16, y i := by
  rw [OrthonormalBasis.repr_apply_apply, hb0]
  exact u0_35_inner_toLp y

private lemma norm_sq_toLp16 (y : Fin 16 → ℝ) :
    ‖(toLp 2 y : EuclideanSpace ℝ (Fin 16))‖ ^ 2 = ∑ i : Fin 16, (y i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

private lemma sum_sq_succ_repr_toLp
    (b : OrthonormalBasis (Fin 16) ℝ (EuclideanSpace ℝ (Fin 16))) (hb0 : b 0 = u0_35)
    (y : Fin 16 → ℝ) :
    (∑ i : Fin 15, (b.repr (toLp 2 y) i.succ) ^ 2) =
      (∑ i : Fin 16, (y i) ^ 2) - (∑ i : Fin 16, y i) ^ 2 / 16 := by
  have hparse := sum_sq_repr_eq_norm_sq b (toLp 2 y)
  rw [Fin.sum_univ_succ] at hparse
  rw [norm_sq_toLp16] at hparse
  rw [repr_zero_toLp b hb0 y] at hparse
  have hsq0 : ((1 / 4 : ℝ) * (∑ i : Fin 16, y i)) ^ 2 =
      (∑ i : Fin 16, y i) ^ 2 / 16 := by ring
  rw [hsq0] at hparse
  linarith

private lemma sampleVar35_affine16 (a b : ℝ) (x : Fin 16 → ℝ) :
    sampleVar35 (fun i : Fin 16 => a * x i + b) = a ^ 2 * sampleVar35 x := by
  have hmean : (((16 : ℕ) : ℝ)⁻¹) * ∑ i : Fin 16, (a * x i + b) =
      a * ((((16 : ℕ) : ℝ)⁻¹) * ∑ i : Fin 16, x i) + b := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp only [sampleVar35, sampleMean35]
  rw [hmean]
  have hsum : (∑ i : Fin 16, (a * x i + b - (a * ((((16 : ℕ) : ℝ)⁻¹) * ∑ j : Fin 16, x j) + b)) ^ 2) =
      a ^ 2 * ∑ i : Fin 16, (x i - (((16 : ℕ) : ℝ)⁻¹) * ∑ j : Fin 16, x j) ^ 2 := by
    calc (∑ i : Fin 16, (a * x i + b - (a * ((((16 : ℕ) : ℝ)⁻¹) * ∑ j : Fin 16, x j) + b)) ^ 2)
        = ∑ i : Fin 16, a ^ 2 * (x i - (((16 : ℕ) : ℝ)⁻¹) * ∑ j : Fin 16, x j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = a ^ 2 * ∑ i : Fin 16, (x i - (((16 : ℕ) : ℝ)⁻¹) * ∑ j : Fin 16, x j) ^ 2 := by
          conv_rhs => rw [Finset.mul_sum]
  rw [hsum]
  ring

private lemma fifteen_sampleVar35_eq (x : Fin 16 → ℝ) :
    (15 : ℝ) * sampleVar35 x =
      (∑ i : Fin 16, (x i) ^ 2) - (∑ i : Fin 16, x i) ^ 2 / 16 := by
  have hmean : sampleMean35 x = (16 : ℝ)⁻¹ * ∑ i : Fin 16, x i := rfl
  have hsum : ∑ i : Fin 16, x i = (16 : ℝ) * sampleMean35 x := by
    rw [hmean]
    field_simp
  have hraw : sampleVar35 x = ((16 : ℝ) - 1)⁻¹ *
      (∑ i : Fin 16, (x i - sampleMean35 x) ^ 2) := rfl
  have hcenter : ∑ i : Fin 16, (x i - sampleMean35 x) ^ 2 =
      (∑ i : Fin 16, (x i) ^ 2) - (16 : ℝ) * (sampleMean35 x) ^ 2 := by
    calc ∑ i : Fin 16, (x i - sampleMean35 x) ^ 2
        = ∑ i : Fin 16, ((x i) ^ 2 - 2 * sampleMean35 x * x i +
            (sampleMean35 x) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = (∑ i : Fin 16, (x i) ^ 2) - 2 * sampleMean35 x * (∑ i : Fin 16, x i) +
            ∑ i : Fin 16, (sampleMean35 x) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i : Fin 16, (x i) ^ 2) - 2 * sampleMean35 x * ((16 : ℝ) * sampleMean35 x) +
            (16 : ℝ) * (sampleMean35 x) ^ 2 := by
          rw [hsum]
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = (∑ i : Fin 16, (x i) ^ 2) - (16 : ℝ) * (sampleMean35 x) ^ 2 := by
          ring
  rw [hraw, hcenter]
  have hm2 : (16 : ℝ) * (sampleMean35 x) ^ 2 = (∑ i : Fin 16, x i) ^ 2 / 16 := by
    rw [hmean]
    field_simp
  rw [hm2]
  norm_num
  ring

private lemma hasLaw_pivot35 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (μ σ : ℝ) (hσ : 0 < σ) (X : Fin 16 → Ω → ℝ)
    (hLawX : ∀ i : Fin 16, HasLaw (X i) (gaussianReal μ (Real.toNNReal (σ ^ 2))) P)
    (hIndepX : iIndepFun X P) :
    HasLaw (fun ω : Ω => 15 * sampleVar35 (fun i : Fin 16 => X i ω) / σ ^ 2)
      (chiSquareMeasure35 15) P := by
  obtain ⟨b, hb0⟩ := exists_basis_u0_35
  let Y : Fin 16 → Ω → ℝ := fun i ω => (X i ω - μ) / σ
  let Z : Ω → EuclideanSpace ℝ (Fin 16) := fun ω => toLp 2 (fun i : Fin 16 => Y i ω)
  have hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin 16))) P := by
    simpa [Z, Y] using hasLaw_sampleVec μ σ hσ X hLawX hIndepX
  let C : Fin 16 → Ω → ℝ := fun i ω => b.repr (Z ω) i
  have hCvec : HasLaw (fun ω : Ω => fun i : Fin 16 => C i ω)
      (Measure.pi fun _ : Fin 16 => gaussianReal 0 1) P := by
    simpa [C] using hasLaw_basis_coords b Z hZ
  have hCi : ∀ i : Fin 16, HasLaw (C i) (gaussianReal 0 1) P := by
    intro i
    have heval : HasLaw (fun x : Fin 16 → ℝ => x i) (gaussianReal 0 1)
        (Measure.pi fun _ : Fin 16 => gaussianReal 0 1) := by
      simpa [Function.eval] using
        (measurePreserving_eval (μ := fun _ : Fin 16 => gaussianReal 0 1) i).hasLaw
    simpa [C, Function.comp_def] using heval.comp hCvec
  have hCindep : iIndepFun C P := by
    have h := iIndepFun_iff_hasLaw_pi_pi (μ := fun _ : Fin 16 => gaussianReal 0 1) hCi
    exact h.mpr (by simpa using hCvec)
  let D : Fin 15 → Ω → ℝ := fun i => C i.succ
  have hDi : ∀ i : Fin 15, HasLaw (D i) (gaussianReal 0 1) P :=
    fun i => hCi i.succ
  have hDindep : iIndepFun D P := by
    have h := hCindep.precomp (g := Fin.succ) (Fin.succ_injective 15)
    simpa [D, Function.comp_def] using h
  have hTlaw := hasLaw_sum_sq_gauss D hDi hDindep
  have hpivot_eq : (fun ω : Ω => ∑ i : Fin 15, (D i ω) ^ 2) =
      fun ω : Ω => 15 * sampleVar35 (fun i : Fin 16 => X i ω) / σ ^ 2 := by
    ext ω
    have hparse := sum_sq_succ_repr_toLp b hb0 (fun i : Fin 16 => Y i ω)
    have hL : (∑ i : Fin 15, (D i ω) ^ 2) =
        ∑ i : Fin 15, (b.repr (toLp 2 (fun i : Fin 16 => Y i ω)) i.succ) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [D, C, Z]
    rw [hL, hparse]
    have hYaff : (fun i : Fin 16 => Y i ω) =
        fun i : Fin 16 => σ⁻¹ * X i ω + (-μ / σ) := by
      ext i
      unfold Y
      field_simp [hσ.ne']
      ring
    have h15Y := fifteen_sampleVar35_eq (fun i : Fin 16 => Y i ω)
    have hSvar : sampleVar35 (fun i : Fin 16 => Y i ω) =
        (σ ^ 2)⁻¹ * sampleVar35 (fun i : Fin 16 => X i ω) := by
      rw [hYaff, sampleVar35_affine16, inv_pow]
    rw [← h15Y, hSvar]
    ring
  rw [hpivot_eq] at hTlaw
  exact hTlaw

private instance chiSquare35_nullSingleton : NullSingletonClass (chiSquareMeasure35 15) := by
  unfold chiSquareMeasure35 gammaMeasure gammaPDF
  infer_instance

private lemma continuous_cdf_of_nullSingleton (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hleft : leftLim (cdf μ) x = cdf μ x := by
    have hsing : μ {x} = ENNReal.ofReal (cdf μ x - leftLim (cdf μ) x) := by
      have h := StieltjesFunction.measure_singleton (cdf μ) x
      rw [measure_cdf] at h
      exact h
    rw [measure_singleton (μ := μ) x] at hsing
    have hnonneg : 0 ≤ cdf μ x - leftLim (cdf μ) x :=
      sub_nonneg.mpr ((monotone_cdf (μ := μ)).leftLim_le le_rfl)
    have hle : cdf μ x - leftLim (cdf μ) x ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp hsing.symm
    have hzero : cdf μ x - leftLim (cdf μ) x = 0 := le_antisymm hle hnonneg
    linarith
  have hright : rightLim (cdf μ) x = cdf μ x :=
    ((cdf μ).right_continuous x).rightLim_eq
  exact (monotone_cdf (μ := μ)).continuousAt_iff_leftLim_eq_rightLim.mpr
    (by rw [hleft, hright])

private lemma cdf_quantile_eq_of_continuous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cdf μ (sSup {x : ℝ | cdf μ x ≤ p}) = p := by
  let S : Set ℝ := {x : ℝ | cdf μ x ≤ p}
  have hne : S.Nonempty := by
    have hev : ∀ᶠ x : ℝ in Filter.atBot, cdf μ x ∈ Set.Iio p :=
      (tendsto_cdf_atBot (μ := μ)).eventually (Iio_mem_nhds hp0)
    obtain ⟨x0, hx0⟩ := hev.exists
    exact ⟨x0, by change cdf μ x0 ≤ p; exact le_of_lt hx0⟩
  have hbdd : BddAbove S := by
    have hev : ∀ᶠ x : ℝ in Filter.atTop, cdf μ x ∈ Set.Ioi p :=
      (tendsto_cdf_atTop (μ := μ)).eventually (Ioi_mem_nhds hp1)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    refine ⟨M, fun y hy => ?_⟩
    by_contra hle
    have hlt : M < y := lt_of_not_ge hle
    have hc := hM y hlt.le
    rw [Set.mem_Ioi] at hc
    exact not_lt_of_ge hy hc
  let Q : ℝ := sSup S
  have hQ : sSup S = Q := rfl
  have hupper : ∀ x ∈ S, x ≤ Q := fun x hx => le_csSup hbdd hx
  have hle : cdf μ Q ≤ p := by
    by_contra hnot
    have hpF : p < cdf μ Q := lt_of_not_ge hnot
    have hε : 0 < (cdf μ Q - p) / 2 := by linarith
    have hnear := Metric.continuousAt_iff.mp (hcont.continuousAt (x := Q)) _ hε
    obtain ⟨δ, hδpos, hδ⟩ := hnear
    have hbound : ∀ x ∈ S, x ≤ Q - δ / 2 := by
      intro x hx
      by_contra hlt
      have hxQ : x ≤ Q := hupper x hx
      have hxgt : Q - δ / 2 < x := lt_of_not_ge hlt
      have hdist : dist x Q < δ := by
        rw [Real.dist_eq]
        have hdiff : Q - x < δ / 2 := by linarith
        rw [abs_of_nonpos (by linarith : x - Q ≤ 0)]
        linarith
      have hF := hδ hdist
      rw [Real.dist_eq] at hF
      have hFpos : p < cdf μ x := by
        have habs : |cdf μ x - cdf μ Q| < (cdf μ Q - p) / 2 := hF
        have hge : -( (cdf μ Q - p) / 2) < cdf μ x - cdf μ Q := by
          rw [abs_lt] at habs
          exact habs.1
        linarith
      have hxle : cdf μ x ≤ p := hx
      exact (not_lt_of_ge hxle) hFpos
    have hleQ : Q ≤ Q - δ / 2 := csSup_le hne hbound
    linarith
  have hge : p ≤ cdf μ Q := by
    by_contra hnot
    have hFp : cdf μ Q < p := lt_of_not_ge hnot
    have hε : 0 < (p - cdf μ Q) / 2 := by linarith
    have hnear := Metric.continuousAt_iff.mp (hcont.continuousAt (x := Q)) _ hε
    obtain ⟨δ, hδpos, hδ⟩ := hnear
    let y : ℝ := Q + δ / 2
    have hdist : dist y Q < δ := by
      rw [Real.dist_eq]
      have : y - Q = δ / 2 := by dsimp [y]; ring
      rw [this, abs_of_pos (by linarith)]
      linarith
    have hF := hδ hdist
    rw [Real.dist_eq] at hF
    have hFlt : cdf μ y < p := by
      rw [abs_lt] at hF
      linarith
    have hyS : y ∈ S := by change cdf μ y ≤ p; exact le_of_lt hFlt
    have hyQ : y ≤ Q := hupper y hyS
    dsimp [y] at hyQ
    linarith
  exact le_antisymm hle hge

private lemma chiSquare35_cdf_zero : cdf (chiSquareMeasure35 15) 0 = 0 := by
  unfold chiSquareMeasure35
  rw [cdf_gammaMeasure_eq_integral (by norm_num) (by norm_num)]
  refine setIntegral_eq_zero_of_forall_eq_zero ?_
  intro x hx
  rw [Set.mem_Iic] at hx
  by_cases hx0 : x = 0
  · subst x
    unfold gammaPDFReal
    simp only [le_refl, ite_true]
    norm_num
  · have hxn : x < 0 := lt_of_le_of_ne hx hx0
    unfold gammaPDFReal
    rw [ite_eq_right (not_le.mpr hxn)]

private lemma quantileSet_bddAbove {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} (hp1 : p < 1) :
    BddAbove {x : ℝ | cdf μ x ≤ p} := by
  have hev : ∀ᶠ x : ℝ in Filter.atTop, cdf μ x ∈ Set.Ioi p :=
    (tendsto_cdf_atTop (μ := μ)).eventually (Ioi_mem_nhds hp1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨M, fun y hy => ?_⟩
  by_contra hle
  have hlt : M < y := lt_of_not_ge hle
  have hc := hM y hlt.le
  rw [Set.mem_Ioi] at hc
  exact not_lt_of_ge hy hc

private lemma chiSquareQuantile35_high :
    cdf (chiSquareMeasure35 15) (chiSquareQuantile35 15 (39 / 40)) = 39 / 40 := by
  unfold chiSquareQuantile35
  exact cdf_quantile_eq_of_continuous (continuous_cdf_of_nullSingleton _)
    (by norm_num) (by norm_num)

private lemma chiSquareQuantile35_low :
    cdf (chiSquareMeasure35 15) (chiSquareQuantile35 15 (1 / 40)) = 1 / 40 := by
  unfold chiSquareQuantile35
  exact cdf_quantile_eq_of_continuous (continuous_cdf_of_nullSingleton _)
    (by norm_num) (by norm_num)

private lemma chiSquareQuantile35_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < chiSquareQuantile35 15 p := by
  let F : ℝ → ℝ := fun x => cdf (chiSquareMeasure35 15) x
  have hcont : Continuous F := continuous_cdf_of_nullSingleton _
  have hF0 : F 0 = 0 := chiSquare35_cdf_zero
  have hnear := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : ℝ))) p hp0
  obtain ⟨δ, hδpos, hδ⟩ := hnear
  let x : ℝ := min (δ / 2) (1 / 2)
  have hxpos : 0 < x := by
    have : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδpos) (by norm_num)
    simpa [x] using this
  have hxδ : x < δ := by
    have hxle : x ≤ δ / 2 := min_le_left _ _
    have hxhalf : x ≤ 1 / 2 := min_le_right _ _
    have hδhalf : δ / 2 < δ := by linarith
    linarith
  have hFx : F x < p := by
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hxpos]
      exact hxδ
    have h := hδ hdist
    rw [Real.dist_eq, hF0, sub_zero, abs_of_nonneg (cdf_nonneg (chiSquareMeasure35 15) x)] at h
    exact h
  have hmem : x ∈ {y : ℝ | F y ≤ p} := le_of_lt hFx
  have hbdd : BddAbove {y : ℝ | F y ≤ p} := quantileSet_bddAbove hp1
  have hle : x ≤ chiSquareQuantile35 15 p := by
    unfold chiSquareQuantile35
    exact le_csSup hbdd hmem
  linarith

theorem p3_5_1 : p3_5_1_stmt := by
  refine ⟨rfl, rfl, ?_⟩
  intro Ω _ P _ μ σ hσ X hLawX hIndepX
  let q_lo : ℝ := chiSquareQuantile35 15 (1 / 40)
  let q_hi : ℝ := chiSquareQuantile35 15 (39 / 40)
  have hqlo_pos : 0 < q_lo := chiSquareQuantile35_pos (by norm_num) (by norm_num)
  have hqhi_pos : 0 < q_hi := chiSquareQuantile35_pos (by norm_num) (by norm_num)
  have hqlo_le_hi : q_lo ≤ q_hi := by
    by_contra h
    have hlt : q_hi < q_lo := lt_of_not_ge h
    have hle := (monotone_cdf (μ := chiSquareMeasure35 15)) hlt.le
    change cdf (chiSquareMeasure35 15) q_hi ≤ cdf (chiSquareMeasure35 15) q_lo at hle
    rw [chiSquareQuantile35_high, chiSquareQuantile35_low] at hle
    norm_num at hle
  let U : Ω → ℝ := fun ω => 15 * sampleVar35 (fun i : Fin 16 => X i ω) / σ ^ 2
  have hU : HasLaw U (chiSquareMeasure35 15) P := by
    simpa [U] using hasLaw_pivot35 μ σ hσ X hLawX hIndepX
  have hset : {ω : Ω | ciLowerStat35 (fun i : Fin 16 => X i ω) ≤ σ ^ 2 ∧
      σ ^ 2 ≤ ciUpperStat35 (fun i : Fin 16 => X i ω)} =
      {ω : Ω | q_lo ≤ U ω ∧ U ω ≤ q_hi} := by
    ext ω
    let s : ℝ := sampleVar35 (fun i : Fin 16 => X i ω)
    have hσ2pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
    have hciL : ciLowerStat35 (fun i : Fin 16 => X i ω) = 15 * s / q_hi := by
      unfold ciLowerStat35
      dsimp only [s, q_hi]
      norm_num
    have hciU : ciUpperStat35 (fun i : Fin 16 => X i ω) = 15 * s / q_lo := by
      unfold ciUpperStat35
      dsimp only [s, q_lo]
      norm_num
    have hUω : U ω = 15 * s / σ ^ 2 := by
      unfold U
      dsimp only [s]
    have hiff1 : (15 * s / q_hi ≤ σ ^ 2) ↔ (15 * s / σ ^ 2 ≤ q_hi) := by
      rw [div_le_iff₀ hqhi_pos, div_le_iff₀ hσ2pos, mul_comm (σ ^ 2) q_hi]
    have hiff2 : (σ ^ 2 ≤ 15 * s / q_lo) ↔ (q_lo ≤ 15 * s / σ ^ 2) := by
      rw [le_div_iff₀ hqlo_pos, le_div_iff₀ hσ2pos, mul_comm (σ ^ 2) q_lo]
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, hciL, hciU, hUω]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hiff2.mp h2, hiff1.mp h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hiff1.mpr h2, hiff2.mpr h1⟩
  have hIcc_val : (chiSquareMeasure35 15).real {x : ℝ | q_lo ≤ x ∧ x ≤ q_hi} = 19 / 20 := by
    have hIio_sub : Set.Iio q_lo ⊆ Set.Iic q_hi := fun x hx =>
      le_trans (le_of_lt hx) hqlo_le_hi
    have hsetIcc : {x : ℝ | q_lo ≤ x ∧ x ≤ q_hi} = Set.Iic q_hi \ Set.Iio q_lo := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, not_lt.mpr h1⟩
      · rintro ⟨h2, h3⟩
        exact ⟨le_of_not_gt h3, h2⟩
    rw [hsetIcc, measureReal_sdiff hIio_sub measurableSet_Iio]
    rw [← cdf_eq_real (μ := chiSquareMeasure35 15) q_hi]
    have hIio : (chiSquareMeasure35 15).real (Set.Iio q_lo) =
        cdf (chiSquareMeasure35 15) q_lo := by
      rw [measureReal_congr (Iio_ae_eq_Iic' (μ := chiSquareMeasure35 15) (measure_singleton q_lo))]
      exact (cdf_eq_real (μ := chiSquareMeasure35 15) q_lo).symm
    rw [hIio]
    change cdf (chiSquareMeasure35 15) q_hi - cdf (chiSquareMeasure35 15) q_lo = 19 / 20
    rw [chiSquareQuantile35_high, chiSquareQuantile35_low]
    norm_num
  calc P.real {ω : Ω | ciLowerStat35 (fun i : Fin 16 => X i ω) ≤ σ ^ 2 ∧
        σ ^ 2 ≤ ciUpperStat35 (fun i : Fin 16 => X i ω)}
      = P.real {ω : Ω | q_lo ≤ U ω ∧ U ω ≤ q_hi} := by rw [hset]
    _ = (chiSquareMeasure35 15).real {x : ℝ | q_lo ≤ x ∧ x ≤ q_hi} := by
        exact hU.measureReal_eq (by simpa [Set.Icc] using
          (measurableSet_Icc (a := q_lo) (b := q_hi)))
    _ = 19 / 20 := hIcc_val


private lemma mills_integral_lower {a : ℝ} (ha : 0 < a) :
    a / (a ^ 2 + 1) ≤ ∫ t : ℝ in Set.Ioi (0 : ℝ), Real.exp (-(a * t + t ^ 2 / 2)) := by
  let f : ℝ → ℝ := fun t => Real.exp (-(a * t + t ^ 2 / 2))
  have hf_k : ∀ k : ℕ, IntegrableOn (fun t : ℝ => t ^ k * f t) (Set.Ioi (0 : ℝ)) volume := by
    intro k
    have hdecay : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-a * t)) (Set.Ioi (0 : ℝ)) volume := by
      have hk : (-1 : ℝ) < (k : ℝ) := by
        have h0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
        linarith
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := a)
        hk (by norm_num) ha
      convert h using 1
      ext t
      rw [Real.rpow_natCast, Real.rpow_one]
    have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ k * f t)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have : Continuous (fun t : ℝ => t ^ k * f t) := by
        unfold f
        fun_prop
      exact this.aestronglyMeasurable
    have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖t ^ k * f t‖ ≤ ‖t ^ k * Real.exp (-a * t)‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0 k) (Real.exp_pos _).le),
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0 k) (Real.exp_pos _).le)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0 k)
      rw [Real.exp_le_exp]
      nlinarith [sq_nonneg t]
    exact Integrable.mono hdecay hmeas hbound
  have hderiv1 : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -f t)
      ((a + x) * f x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h3 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      convert h2.div_const 2 using 1
      ring
    have hpoly : HasDerivAt (fun t : ℝ => a * t + t ^ 2 / 2) (a + x) x := h1.add h3
    have hnegpoly : HasDerivAt (fun t : ℝ => -(a * t + t ^ 2 / 2)) (-(a + x)) x := hpoly.neg
    have hder0 := hnegpoly.exp.neg
    have hder : HasDerivAt (fun t : ℝ => -f t)
        (-(Real.exp (-(a * x + x ^ 2 / 2)) * (-(a + x)))) x := by
      refine hder0.congr_of_eventuallyEq ?_
      filter_upwards with t
      simp [f]
    refine hder.congr_deriv ?_
    simp [f]
    ring
  have hderiv2 : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -t * f t)
        ((x ^ 2 + a * x - 1) * f x) x := by
    intro x hx
    have hcalc := (hasDerivAt_id x).mul (hderiv1 x hx)
    have hfun : (id * fun t : ℝ => -f t) = fun t : ℝ => -t * f t := by
      ext t
      simp only [Pi.mul_apply, id_eq]
      ring
    rw [hfun] at hcalc
    refine hcalc.congr_deriv ?_
    change 1 * -f x + x * ((a + x) * f x) = (x ^ 2 + a * x - 1) * f x
    ring
  have hf0 : f 0 = 1 := by simp [f]
  have hI_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
    simpa using hf_k 0
  have hJ_int : IntegrableOn (fun t : ℝ => t * f t) (Set.Ioi (0 : ℝ)) volume := by
    simpa using hf_k 1
  have hK_int : IntegrableOn (fun t : ℝ => t ^ 2 * f t) (Set.Ioi (0 : ℝ)) volume := by
    simpa using hf_k 2
  have hInt1 : IntegrableOn (fun t : ℝ => (a + t) * f t) (Set.Ioi (0 : ℝ)) volume := by
    have hfun : (fun t : ℝ => (a + t) * f t) = fun t => a * f t + t * f t := by
      ext t; ring
    rw [hfun]
    exact (hI_int.const_mul a).add hJ_int
  have hInt2 : IntegrableOn (fun t : ℝ => (t ^ 2 + a * t - 1) * f t) (Set.Ioi (0 : ℝ)) volume := by
    have hfun : (fun t : ℝ => (t ^ 2 + a * t - 1) * f t) =
        fun t => t ^ 2 * f t + a * (t * f t) - f t := by
      ext t; ring
    rw [hfun]
    exact (hK_int.add (hJ_int.const_mul a)).sub hI_int
  have hfg : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero (g := fun t : ℝ => Real.exp (-a * t)) (fun t => (Real.exp_pos _).le)
      ?_ ?_
    · intro t
      unfold f
      rw [Real.exp_le_exp]
      nlinarith [sq_nonneg t]
    · simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s := 0) (b := a) ha
  have hnegfg : Tendsto (fun t : ℝ => -f t) atTop (𝓝 0) := by
    simpa using hfg.neg
  have htf : Tendsto (fun t : ℝ => t * f t) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t : ℝ => t * Real.exp (-a * t)) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg ht (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      refine mul_le_mul_of_nonneg_left ?_ ht
      change Real.exp (-(a * t + t ^ 2 / 2)) ≤ Real.exp (-a * t)
      rw [Real.exp_le_exp]
      nlinarith [sq_nonneg t]
    · have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s := 1) (b := a) ha
      simpa [Real.rpow_one] using h
  let I : ℝ := ∫ t : ℝ in Set.Ioi (0 : ℝ), f t
  let J : ℝ := ∫ t : ℝ in Set.Ioi (0 : ℝ), t * f t
  let K : ℝ := ∫ t : ℝ in Set.Ioi (0 : ℝ), t ^ 2 * f t
  have hFTC1 : ∫ t : ℝ in Set.Ioi (0 : ℝ), (a + t) * f t = 1 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
      (f := fun t : ℝ => -f t) (f' := fun t : ℝ => (a + t) * f t)
      hderiv1 hInt1 hnegfg
    rw [h]
    simp [hf0]
  have hIJ_eq : ∫ t : ℝ in Set.Ioi (0 : ℝ), (a + t) * f t = a * I + J := by
    have hfun : (fun t : ℝ => (a + t) * f t) = fun t => a * f t + t * f t := by
      ext t; ring
    rw [hfun, integral_add (hI_int.const_mul a) hJ_int, integral_const_mul]
  have hIJ : a * I + J = 1 := by
    rw [← hIJ_eq]
    exact hFTC1
  have hnegft : Tendsto (fun t : ℝ => -t * f t) atTop (𝓝 0) := by
    simpa [neg_mul, neg_zero] using htf.neg
  have hFTC2 : ∫ t : ℝ in Set.Ioi (0 : ℝ), (t ^ 2 + a * t - 1) * f t = 0 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
      (f := fun t : ℝ => -t * f t) (f' := fun t : ℝ => (t ^ 2 + a * t - 1) * f t)
      hderiv2 hInt2 hnegft
    simpa using h
  have hIK_eq : ∫ t : ℝ in Set.Ioi (0 : ℝ), (t ^ 2 + a * t - 1) * f t =
      K + a * J - I := by
    have hfun : (fun t : ℝ => (t ^ 2 + a * t - 1) * f t) =
        ((fun t : ℝ => t ^ 2 * f t) + (fun t : ℝ => a * (t * f t))) -
          (fun t : ℝ => f t) := by
      ext t
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [hfun, integral_sub' (hK_int.add (hJ_int.const_mul a)) hI_int,
      integral_add' hK_int (hJ_int.const_mul a), integral_const_mul]
  have hIK : K + a * J - I = 0 := by
    rw [← hIK_eq]
    exact hFTC2
  have hK_eq : K = I - a * J := by linarith
  have hI_nonneg : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg (fun t => (Real.exp_pos _).le)
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    exact integral_nonneg (fun t => mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)
  have hI_ne : I ≠ 0 := by
    intro hzero
    have hJeq : J = 1 := by
      rw [hzero] at hIJ
      simpa using hIJ
    have hKeq : K = -a := by
      rw [hzero, hJeq] at hK_eq
      linarith
    have hKneg : K < 0 := by
      rw [hKeq]
      linarith
    exact (not_lt_of_ge hK_nonneg) hKneg
  have hI_pos : 0 < I := lt_of_le_of_ne hI_nonneg (Ne.symm hI_ne)
  let c : ℝ := J / I
  have hquad_nonneg : 0 ≤ K - 2 * c * J + c ^ 2 * I := by
    have hnonneg : 0 ≤ ∫ t : ℝ in Set.Ioi (0 : ℝ), (t - c) ^ 2 * f t := by
      refine integral_nonneg fun t => ?_
      exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hquad_eq : ∫ t : ℝ in Set.Ioi (0 : ℝ), (t - c) ^ 2 * f t =
        K - 2 * c * J + c ^ 2 * I := by
      have hfun : (fun t : ℝ => (t - c) ^ 2 * f t) =
          ((fun t : ℝ => t ^ 2 * f t) - (fun t : ℝ => (2 * c) * (t * f t))) +
            (fun t : ℝ => c ^ 2 * f t) := by
        ext t
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      have hA : IntegrableOn (fun t : ℝ => t ^ 2 * f t) (Set.Ioi (0 : ℝ)) volume := hK_int
      have hB : IntegrableOn (fun t : ℝ => (2 * c) * (t * f t)) (Set.Ioi (0 : ℝ)) volume :=
        hJ_int.const_mul (2 * c)
      have hC : IntegrableOn (fun t : ℝ => c ^ 2 * f t) (Set.Ioi (0 : ℝ)) volume :=
        hI_int.const_mul (c ^ 2)
      rw [hfun, integral_add' (hA.sub hB) hC, integral_sub' hA hB,
        integral_const_mul, integral_const_mul]
    rwa [hquad_eq] at hnonneg
  have hdisc : J ^ 2 ≤ I * K := by
    have hdiff : I * (K - 2 * c * J + c ^ 2 * I) = I * K - J ^ 2 := by
      dsimp [c]
      field_simp [hI_ne]
      ring
    have hmul := mul_nonneg hI_pos.le hquad_nonneg
    rw [hdiff] at hmul
    linarith
  have hdisc2 : J ^ 2 ≤ I * (I - a * J) := by
    rwa [hK_eq] at hdisc
  have hcleared : 0 ≤ I ^ 2 - a * I * J - J ^ 2 := by linarith
  have hr : c ^ 2 + a * c ≤ 1 := by
    have hdiv : (I ^ 2 - a * I * J - J ^ 2) / I ^ 2 =
        1 - a * c - c ^ 2 := by
      dsimp [c]
      field_simp [hI_ne]
    have hnn : 0 ≤ (I ^ 2 - a * I * J - J ^ 2) / I ^ 2 :=
      div_nonneg hcleared (sq_nonneg I)
    have h' : 0 ≤ 1 - a * c - c ^ 2 := by
      rw [← hdiv]
      exact hnn
    dsimp [c] at h'
    dsimp [c]
    linarith
  have har : a * c ≤ 1 := by
    have hcsq : 0 ≤ c ^ 2 := sq_nonneg c
    linarith
  have hprod : I * (a + c) = 1 := by
    have h : I * (a + c) = a * I + J := by
      dsimp [c]
      field_simp [hI_ne]
    rw [h]
    exact hIJ
  have hsum_pos : 0 < a + c := by
    by_contra hnot
    have hle : a + c ≤ 0 := le_of_not_gt hnot
    have hnonpos : I * (a + c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hI_pos.le hle
    linarith
  have hIeq : I = 1 / (a + c) := by
    calc I = I * (a + c) / (a + c) := by field_simp [hsum_pos.ne']
      _ = 1 / (a + c) := by rw [hprod]
  have hdenpos : 0 < a ^ 2 + 1 := by positivity
  have hac : a * (a + c) ≤ a ^ 2 + 1 := by
    have : a * (a + c) = a ^ 2 + a * c := by ring
    rw [this]
    linarith
  rw [div_le_iff₀ hdenpos]
  calc a = a * 1 := (mul_one a).symm
    _ = a * (I * (a + c)) := by rw [hprod]
    _ = I * (a * (a + c)) := by ring
    _ ≤ I * (a ^ 2 + 1) := mul_le_mul_of_nonneg_left hac hI_pos.le

private lemma real_withDensity_mills (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfm : Measurable f) {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).real s = ∫ x in s, f x := by
  rw [measureReal_def, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict s)
    (by filter_upwards with x; exact hf x) (hfm.aestronglyMeasurable.restrict)).symm

private lemma gaussianReal01_eq_mills :
    gaussianReal 0 1 = volume.withDensity
      (fun x : ℝ => ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)]
  rfl

private lemma gaussianPDFReal01_eq_mills (x : ℝ) :
    gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]

private lemma gaussian_tail_lower {a : ℝ} (ha : 0 < a) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2) * (a / (a ^ 2 + 1)) ≤
      (gaussianReal 0 1).real (Set.Ioi a) := by
  have hconst_pos : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hreal : (gaussianReal 0 1).real (Set.Ioi a) =
      ∫ x in Set.Ioi a, gaussianPDFReal 0 1 x := by
    rw [gaussianReal01_eq_mills, real_withDensity_mills (gaussianPDFReal 0 1)
      (gaussianPDFReal_nonneg 0 1) (measurable_gaussianPDFReal 0 1) measurableSet_Ioi]
  rw [hreal]
  have hpdf_eq : Set.EqOn (fun x : ℝ => gaussianPDFReal 0 1 x)
      (fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
      (Set.Ioi a) := by
    intro x _
    exact gaussianPDFReal01_eq_mills x
  rw [setIntegral_congr_fun measurableSet_Ioi hpdf_eq]
  rw [integral_const_mul]
  have hshift : (∫ t : ℝ in Set.Ioi (0 : ℝ), Real.exp (-((a + t) ^ 2 / 2))) =
      ∫ t : ℝ in Set.Ioi a, Real.exp (-t ^ 2 / 2) := by
    let g : ℝ → ℝ := fun x => Set.Ioi a |>.indicator (fun x => Real.exp (-x ^ 2 / 2)) x
    have hg : (∫ t : ℝ in Set.Ioi a, Real.exp (-t ^ 2 / 2)) = ∫ t : ℝ, g t := by
      rw [← integral_indicator measurableSet_Ioi]
    rw [hg]
    rw [← integral_add_left_eq_self g a]
    have hfun : (fun t : ℝ => g (a + t)) =
        (Set.Ioi (0 : ℝ)).indicator (fun t => Real.exp (-((a + t) ^ 2 / 2))) := by
      ext t
      dsimp [g]
      by_cases ht : 0 < t
      · have hta : a + t ∈ Set.Ioi a := by simpa [Set.mem_Ioi] using (by linarith : a < a + t)
        rw [Set.indicator_of_mem hta, Set.indicator_of_mem ht]
        congr 1
        ring
      · have hta : a + t ∉ Set.Ioi a := by
          simp only [Set.mem_Ioi, not_lt]
          linarith [le_of_not_gt ht]
        rw [Set.indicator_of_notMem hta, Set.indicator_of_notMem (by simpa using ht)]
    rw [hfun, integral_indicator measurableSet_Ioi]
  rw [← hshift]
  have hfactor : Set.EqOn (fun t : ℝ => Real.exp (-((a + t) ^ 2 / 2)))
      (fun t => Real.exp (-a ^ 2 / 2) * Real.exp (-(a * t + t ^ 2 / 2)))
      (Set.Ioi (0 : ℝ)) := by
    intro t _
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfactor, integral_const_mul]
  have hmills := mills_integral_lower ha
  have hmul : Real.exp (-a ^ 2 / 2) * (a / (a ^ 2 + 1)) ≤
      Real.exp (-a ^ 2 / 2) * (∫ t : ℝ in Set.Ioi (0 : ℝ), Real.exp (-(a * t + t ^ 2 / 2))) :=
    mul_le_mul_of_nonneg_left hmills (Real.exp_pos _).le
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2) * (a / (a ^ 2 + 1))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-a ^ 2 / 2) * (a / (a ^ 2 + 1))) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-a ^ 2 / 2) * (∫ t : ℝ in Set.Ioi (0 : ℝ),
          Real.exp (-(a * t + t ^ 2 / 2)))) :=
        mul_le_mul_of_nonneg_left hmul hconst_pos
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-a ^ 2 / 2) * ∫ t : ℝ in Set.Ioi (0 : ℝ),
          Real.exp (-(a * t + t ^ 2 / 2))) := by ring

private noncomputable def tTailLower35 (v : ℝ) : ℝ :=
  if 0 < v then
    (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(2 * Real.sqrt (v / 15)) ^ 2 / 2) *
      ((2 * Real.sqrt (v / 15)) / ((2 * Real.sqrt (v / 15)) ^ 2 + 1))
  else 0

private lemma gaussian_section_lower (v : ℝ) (hv : 0 < v) :
    ENNReal.ofReal (tTailLower35 v) ≤
      (gaussianReal 0 1) {z : ℝ | 2 < z / Real.sqrt (v / 15)} := by
  unfold tTailLower35
  rw [if_pos hv]
  have hden : 0 < Real.sqrt (v / 15) := Real.sqrt_pos.mpr (by positivity)
  have hset : {z : ℝ | 2 < z / Real.sqrt (v / 15)} =
      Set.Ioi (2 * Real.sqrt (v / 15)) := by
    ext z
    rw [Set.mem_setOf_eq, Set.mem_Ioi]
    constructor
    · intro h
      rwa [lt_div_iff₀ hden] at h
    · intro h
      rwa [lt_div_iff₀ hden]
  rw [hset]
  have hle := gaussian_tail_lower (a := 2 * Real.sqrt (v / 15)) (by positivity)
  refine le_trans (ENNReal.ofReal_le_ofReal hle) ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma tTailLower35_nonneg (v : ℝ) : 0 ≤ tTailLower35 v := by
  unfold tTailLower35
  split_ifs with hv
  · positivity
  · rfl

private lemma tTailLower35_measurable : Measurable tTailLower35 := by
  unfold tTailLower35
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hinner : Continuous fun v : ℝ => 2 * Real.sqrt (v / 15) := by fun_prop
  have hexpfun : Continuous fun v : ℝ =>
      Real.exp (-(2 * Real.sqrt (v / 15)) ^ 2 / 2) := by
    have hpowdiv : Continuous fun v : ℝ => (2 * Real.sqrt (v / 15)) ^ 2 / 2 :=
      (hinner.pow 2).div_const 2
    have hnegdiv : Continuous fun v : ℝ => -(2 * Real.sqrt (v / 15)) ^ 2 / 2 := by
      convert continuous_neg.comp hpowdiv using 1
      ext v
      simp only [Function.comp_apply]
      ring
    exact Real.continuous_exp.comp hnegdiv
  have hratio : Continuous fun v : ℝ =>
      (2 * Real.sqrt (v / 15)) / ((2 * Real.sqrt (v / 15)) ^ 2 + 1) := by
    refine hinner.div ((hinner.pow 2).add continuous_const) ?_
    intro v
    positivity
  have hcont : Continuous fun v : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(2 * Real.sqrt (v / 15)) ^ 2 / 2) *
        ((2 * Real.sqrt (v / 15)) / ((2 * Real.sqrt (v / 15)) ^ 2 + 1)) :=
    (continuous_const.mul hexpfun).mul hratio
  exact hcont.measurable

private lemma tTailLower35_bound (v : ℝ) : ‖tTailLower35 v‖ ≤ 1 := by
  unfold tTailLower35
  split_ifs with hv
  · rw [Real.norm_of_nonneg (by positivity)]
    have hc : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
      exact Real.one_le_sqrt.mpr h2pi
    have hexp : Real.exp (-(2 * Real.sqrt (v / 15)) ^ 2 / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (2 * Real.sqrt (v / 15)) ^ 2 / 2 := by positivity
      linarith
    have hratio : (2 * Real.sqrt (v / 15)) /
        ((2 * Real.sqrt (v / 15)) ^ 2 + 1) ≤ 1 := by
      have ha : 0 ≤ 2 * Real.sqrt (v / 15) := by positivity
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg (2 * Real.sqrt (v / 15) - 1 / 2)]
    have hc0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hr0 : 0 ≤ (2 * Real.sqrt (v / 15)) /
        ((2 * Real.sqrt (v / 15)) ^ 2 + 1) := by positivity
    calc (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(2 * Real.sqrt (v / 15)) ^ 2 / 2) *
          ((2 * Real.sqrt (v / 15)) / ((2 * Real.sqrt (v / 15)) ^ 2 + 1))
        ≤ 1 * 1 * 1 := by
          gcongr
      _ = 1 := by ring
  · simp

private lemma tTailLower35_integrable :
    Integrable tTailLower35 (chiSquareMeasure35 15) := by
  haveI : IsProbabilityMeasure (chiSquareMeasure35 15) := inferInstance
  refine Integrable.mono (integrable_const (1 : ℝ)) tTailLower35_measurable.aestronglyMeasurable ?_
  filter_upwards with v
  simpa using tTailLower35_bound v

private lemma tTailLower35_eq_mills {v : ℝ} (hv : 0 < v) :
    tTailLower35 v =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 * v / 15)) *
        (Real.sqrt 15 / 2 * (Real.sqrt v / (v + 15 / 4))) := by
  unfold tTailLower35
  rw [if_pos hv]
  have hsq : (2 * Real.sqrt (v / 15)) ^ 2 = 4 * v / 15 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hexp : -(2 * Real.sqrt (v / 15)) ^ 2 / 2 = -(2 * v / 15) := by
    rw [hsq]; ring
  have hratio : (2 * Real.sqrt (v / 15)) / ((2 * Real.sqrt (v / 15)) ^ 2 + 1) =
      Real.sqrt 15 / 2 * (Real.sqrt v / (v + 15 / 4)) := by
    rw [hsq]
    have hsdiv : Real.sqrt (v / 15) = Real.sqrt v / Real.sqrt 15 := by
      rw [Real.sqrt_div (le_of_lt hv) 15]
    rw [hsdiv]
    have h15pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
    have h15sq : (Real.sqrt 15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have hvc : 0 < v + 15 / 4 := by linarith
    field_simp [h15pos.ne', hv.ne', hvc.ne']
    nlinarith [h15sq]
  rw [hexp, hratio]

private lemma gamma15_mills :
    Real.Gamma (15 / 2 : ℝ) = (135135 / 128 : ℝ) * Real.sqrt Real.pi := by
  rw [show (15 / 2 : ℝ) = 13 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (13 / 2 : ℝ) = 11 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [Real.Gamma_one_half_eq]
  ring

private lemma gammaPDFReal_15_eq_mills {v : ℝ} (hv : 0 < v) :
    gammaPDFReal (15 / 2) (1 / 2) v =
      v ^ (13 / 2 : ℝ) * Real.exp (-(v / 2)) /
        (135135 * Real.sqrt (2 * Real.pi)) := by
  unfold gammaPDFReal
  rw [ite_eq_left (le_of_lt hv)]
  have hpow : ((1 / 2 : ℝ) ^ (15 / 2 : ℝ)) = 1 / (128 * Real.sqrt 2) := by
    rw [Real.div_rpow zero_le_one zero_le_two, Real.one_rpow]
    have h2 : (2 : ℝ) ^ (15 / 2 : ℝ) = 128 * Real.sqrt 2 := by
      rw [show (15 / 2 : ℝ) = ((7 : ℕ) : ℝ) + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rw [Real.rpow_natCast, show (2 : ℝ) ^ 7 = 128 by norm_num, ← Real.sqrt_eq_rpow]
    rw [h2, one_div]
  have hsqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [hpow, gamma15_mills, hsqrt]
  rw [show -(v / 2) = -(1 / 2 * v) by ring]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp [hs2.ne', hsp.ne']
  ring_nf

private lemma integral_withDensity_real_mills (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfm : Measurable f) (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂(volume.withDensity (fun x => ENNReal.ofReal (f x))) =
      ∫ x : ℝ, f x * g x := by
  rw [integral_withDensity_eq_integral_toReal_smul]
  · have htoReal : ∀ x : ℝ, (ENNReal.ofReal (f x)).toReal = f x :=
      fun x => ENNReal.toReal_ofReal (hf x)
    simp_rw [htoReal, smul_eq_mul]
  · exact Measurable.ennreal_ofReal hfm
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

private lemma gammaTail_product_eq_mills {v : ℝ} (hv : 0 < v) :
    gammaPDFReal (15 / 2) (1 / 2) v * tTailLower35 v =
      (Real.sqrt 15 / (4 * Real.pi * 135135)) *
        (v ^ 7 / (v + 15 / 4)) * Real.exp (-(19 / 30 * v)) := by
  rw [gammaPDFReal_15_eq_mills hv, tTailLower35_eq_mills hv]
  have hroot : v ^ (13 / 2 : ℝ) * Real.sqrt v = v ^ 7 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv]
    rw [show (13 / 2 : ℝ) + 1 / 2 = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hvc : 0 < v + 15 / 4 := by linarith
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := by
    rw [Real.sq_sqrt (by positivity)]
  have hspos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hexpcomb : Real.exp (-(v / 2)) * Real.exp (-(2 * v / 15)) =
      Real.exp (-(19 / 30 * v)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hconst : (135135 * Real.sqrt (2 * Real.pi))⁻¹ *
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt 15 / 2)) =
      Real.sqrt 15 / (4 * Real.pi * 135135) := by
    have hsqprod : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi := by
      rw [← sq, hsq]
    have hsinv : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
        (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, hsqprod]
    rw [mul_inv]
    calc 135135⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt 15 / 2))
        = 135135⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.sqrt 15 / 2) := by ring
      _ = 135135⁻¹ * (2 * Real.pi)⁻¹ * (Real.sqrt 15 / 2) := by rw [hsinv]
      _ = Real.sqrt 15 / (4 * Real.pi * 135135) := by field_simp [hpi.ne']; ring
  calc v ^ (13 / 2 : ℝ) * Real.exp (-(v / 2)) / (135135 * Real.sqrt (2 * Real.pi)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 * v / 15)) *
          (Real.sqrt 15 / 2 * (Real.sqrt v / (v + 15 / 4))))
      = ((135135 * Real.sqrt (2 * Real.pi))⁻¹ *
          ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt 15 / 2))) *
          ((v ^ (13 / 2 : ℝ) * Real.sqrt v) / (v + 15 / 4)) *
          (Real.exp (-(v / 2)) * Real.exp (-(2 * v / 15))) := by
        field_simp [hspos.ne', hvc.ne']
    _ = ((135135 * Real.sqrt (2 * Real.pi))⁻¹ *
          ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt 15 / 2))) *
          (v ^ 7 / (v + 15 / 4)) * Real.exp (-(19 / 30 * v)) := by
        rw [hroot, hexpcomb]
    _ = (Real.sqrt 15 / (4 * Real.pi * 135135)) *
          (v ^ 7 / (v + 15 / 4)) * Real.exp (-(19 / 30 * v)) := by
        rw [hconst]

private noncomputable def Qpoly35 (v : ℝ) : ℝ :=
  v ^ 6 - (15 / 4 : ℝ) * v ^ 5 + (15 / 4 : ℝ) ^ 2 * v ^ 4 -
    (15 / 4 : ℝ) ^ 3 * v ^ 3 + (15 / 4 : ℝ) ^ 4 * v ^ 2 -
    (15 / 4 : ℝ) ^ 5 * v

private noncomputable def Qfun35 (v : ℝ) : ℝ :=
  if 0 < v then (Real.sqrt 15 / (4 * Real.pi * 135135)) *
    Qpoly35 v * Real.exp (-(19 / 30 * v)) else 0

private lemma Qpoly35_le_rat {v : ℝ} (hv : 0 < v) :
    Qpoly35 v ≤ v ^ 7 / (v + 15 / 4) := by
  let c : ℝ := 15 / 4
  have hcpos : 0 < c := by norm_num [c]
  have hvc : 0 < v + c := by linarith
  have hQ : Qpoly35 v = (v ^ 7 + c ^ 7) / (v + c) - c ^ 6 := by
    unfold Qpoly35
    dsimp [c]
    field_simp [hvc.ne']
    ring
  have hrem : c ^ 7 / (v + c) ≤ c ^ 6 := by
    rw [div_le_iff₀ hvc]
    have hc6 : 0 ≤ c ^ 6 := by positivity
    have hc7 : c ^ 7 = c ^ 6 * c := by ring
    rw [hc7]
    exact mul_le_mul_of_nonneg_left (by linarith : c ≤ v + c) hc6
  have hsplit : v ^ 7 / (v + c) = (v ^ 7 + c ^ 7) / (v + c) - c ^ 7 / (v + c) := by
    field_simp [hvc.ne']
    ring
  rw [hQ, hsplit]
  linarith

private lemma Qfun35_le_integrand (v : ℝ) :
    Qfun35 v ≤ gammaPDFReal (15 / 2) (1 / 2) v * tTailLower35 v := by
  by_cases hv : 0 < v
  · unfold Qfun35
    rw [if_pos hv, gammaTail_product_eq_mills hv]
    have hfrac := Qpoly35_le_rat hv
    have hconst : 0 ≤ Real.sqrt 15 / (4 * Real.pi * 135135) := by positivity
    have hexp : 0 ≤ Real.exp (-(19 / 30 * v)) := by positivity
    calc (Real.sqrt 15 / (4 * Real.pi * 135135)) * Qpoly35 v *
          Real.exp (-(19 / 30 * v))
        = (Real.sqrt 15 / (4 * Real.pi * 135135) * Real.exp (-(19 / 30 * v))) *
            Qpoly35 v := by ring
      _ ≤ (Real.sqrt 15 / (4 * Real.pi * 135135) * Real.exp (-(19 / 30 * v))) *
            (v ^ 7 / (v + 15 / 4)) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg hconst hexp)
      _ = (Real.sqrt 15 / (4 * Real.pi * 135135)) *
            (v ^ 7 / (v + 15 / 4)) * Real.exp (-(19 / 30 * v)) := by ring
  · unfold Qfun35
    rw [if_neg hv]
    exact mul_nonneg (gammaPDFReal_nonneg (by norm_num) (by norm_num) v)
      (tTailLower35_nonneg v)

private lemma integrableOn_pow_mul_exp_mills (k : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun v : ℝ => v ^ k * Real.exp (-(r * v))) (Set.Ioi (0 : ℝ)) volume := by
  have hk : (-1 : ℝ) < (k : ℝ) := by
    have h0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
    linarith
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := r)
    hk (by norm_num) hr
  convert h using 1
  ext v
  rw [Real.rpow_natCast, Real.rpow_one]
  congr 2
  ring

private lemma integral_pow_exp_Ioi_mills (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ v : ℝ in Set.Ioi (0 : ℝ), v ^ k * Real.exp (-(r * v)) =
      (k.factorial : ℝ) / r ^ (k + 1) := by
  have ha : (0 : ℝ) < (((k + 1 : ℕ) : ℝ)) := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((k + 1 : ℕ) : ℝ)) (r := r) ha hr
  have hpow : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by
    push_cast; ring
  rw [hpow] at h
  have hfun : (fun v : ℝ => v ^ k * Real.exp (-(r * v))) =
      fun v => v ^ (k : ℝ) * Real.exp (-(r * v)) := by
    ext v; rw [Real.rpow_natCast]
  rw [hfun, h]
  have hgamma : Real.Gamma (((k + 1 : ℕ) : ℝ)) = (k.factorial : ℝ) := by
    rw [show (((k + 1 : ℕ) : ℝ)) = ((k : ℝ) + 1) by push_cast; ring]
    simpa using Real.Gamma_nat_eq_factorial k
  rw [Real.rpow_natCast, one_div, inv_pow, hgamma]
  field_simp [hr.ne']

private lemma Qpoly_exp_eq_sum (v : ℝ) :
    Qpoly35 v * Real.exp (-(19 / 30 * v)) =
      ∑ i : Fin 6, (-(15 / 4 : ℝ)) ^ (5 - i.val) *
        (v ^ (i.val + 1) * Real.exp (-(19 / 30 * v))) := by
  rw [Qpoly35, Fin.sum_univ_six]
  norm_num
  ring

private lemma integrableOn_Qpoly_exp_mills :
    IntegrableOn (fun v : ℝ => Qpoly35 v * Real.exp (-(19 / 30 * v)))
      (Set.Ioi (0 : ℝ)) volume := by
  have hlam : (0 : ℝ) < 19 / 30 := by norm_num
  have hfun : (fun v : ℝ => Qpoly35 v * Real.exp (-(19 / 30 * v))) =
      fun v => ∑ i : Fin 6, (-(15 / 4 : ℝ)) ^ (5 - i.val) *
        (v ^ (i.val + 1) * Real.exp (-(19 / 30 * v))) := by
    ext v; exact Qpoly_exp_eq_sum v
  rw [hfun, IntegrableOn]
  exact integrable_finset_sum_mills Finset.univ fun i _ =>
    (integrableOn_pow_mul_exp_mills (i.val + 1) hlam).const_mul _

private lemma integral_Qpoly35_exp_mills :
    (∫ v : ℝ in Set.Ioi (0 : ℝ), Qpoly35 v * Real.exp (-(19 / 30 * v))) =
      2676551236171875 / 228831165184 := by
  have hlam : (0 : ℝ) < 19 / 30 := by norm_num
  have hfun : (fun v : ℝ => Qpoly35 v * Real.exp (-(19 / 30 * v))) =
      fun v => ∑ i : Fin 6, (-(15 / 4 : ℝ)) ^ (5 - i.val) *
        (v ^ (i.val + 1) * Real.exp (-(19 / 30 * v))) := by
    ext v; exact Qpoly_exp_eq_sum v
  rw [hfun]
  change ∫ v : ℝ, (∑ i : Fin 6, (-(15 / 4 : ℝ)) ^ (5 - i.val) *
      (v ^ (i.val + 1) * Real.exp (-(19 / 30 * v)))) ∂(volume.restrict (Set.Ioi (0 : ℝ))) = _
  rw [integral_finset_sum_mills Finset.univ (fun i _ => by
    exact (integrableOn_pow_mul_exp_mills (i.val + 1) hlam).const_mul _)]
  simp_rw [integral_const_mul, integral_pow_exp_Ioi_mills _ hlam]
  rw [Fin.sum_univ_six]
  norm_num

private lemma integral_Qfun35_eq :
    (∫ v : ℝ, Qfun35 v ∂volume) =
      (Real.sqrt 15 / (4 * Real.pi * 135135)) *
        (2676551236171875 / 228831165184) := by
  have hfun : Qfun35 = (Set.Ioi (0 : ℝ)).indicator
      (fun v : ℝ => (Real.sqrt 15 / (4 * Real.pi * 135135)) *
        (Qpoly35 v * Real.exp (-(19 / 30 * v)))) := by
    ext v
    unfold Qfun35
    by_cases hv : 0 < v
    · rw [if_pos hv, Set.indicator_of_mem hv]
      ring
    · rw [if_neg hv, Set.indicator_of_notMem (by simpa using hv)]
  rw [hfun, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_Qpoly35_exp_mills]

private lemma integrable_Qfun35 :
    Integrable Qfun35 volume := by
  have hfun : Qfun35 = (Set.Ioi (0 : ℝ)).indicator
      (fun v : ℝ => (Real.sqrt 15 / (4 * Real.pi * 135135)) *
        (Qpoly35 v * Real.exp (-(19 / 30 * v)))) := by
    ext v
    unfold Qfun35
    by_cases hv : 0 < v
    · rw [if_pos hv, Set.indicator_of_mem hv]
      ring
    · rw [if_neg hv, Set.indicator_of_notMem (by simpa using hv)]
  rw [hfun]
  exact IntegrableOn.integrable_indicator
    (integrableOn_Qpoly_exp_mills.const_mul _) measurableSet_Ioi

private lemma integrable_gammaPDF15_mills :
    Integrable (gammaPDFReal (15 / 2) (1 / 2)) volume := by
  haveI : IsProbabilityMeasure (gammaMeasure (15 / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have h : Integrable (fun _ : ℝ => (1 : ℝ)) (gammaMeasure (15 / 2) (1 / 2)) :=
    integrable_const 1
  unfold gammaMeasure gammaPDF at h
  rw [integrable_withDensity_iff
    (Measurable.ennreal_ofReal (measurable_gammaPDFReal _ _))
    (by filter_upwards with x; exact ENNReal.ofReal_lt_top)] at h
  convert h using 1
  ext x
  rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg (by norm_num) (by norm_num) x)]
  simp

private lemma integrable_gammaTail_integrand_mills :
    Integrable (fun v : ℝ => gammaPDFReal (15 / 2) (1 / 2) v * tTailLower35 v) volume := by
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ => gammaPDFReal (15 / 2) (1 / 2) v * tTailLower35 v) volume :=
    ((measurable_gammaPDFReal _ _).mul tTailLower35_measurable).aestronglyMeasurable
  refine Integrable.mono integrable_gammaPDF15_mills hmeas ?_
  filter_upwards with v
  have hg : 0 ≤ gammaPDFReal (15 / 2) (1 / 2) v :=
    gammaPDFReal_nonneg (by norm_num) (by norm_num) v
  rw [Real.norm_of_nonneg (mul_nonneg hg (tTailLower35_nonneg v)),
    Real.norm_of_nonneg hg]
  have hb := tTailLower35_bound v
  rw [Real.norm_of_nonneg (tTailLower35_nonneg v)] at hb
  exact mul_le_of_le_one_right hg hb

private lemma tTailLower35_integral_lower :
    (1 / 40 : ℝ) ≤ ∫ v : ℝ, tTailLower35 v ∂(chiSquareMeasure35 15) := by
  have hchi : (∫ v : ℝ, tTailLower35 v ∂(chiSquareMeasure35 15)) =
      ∫ v : ℝ, gammaPDFReal (15 / 2) (1 / 2) v * tTailLower35 v := by
    unfold chiSquareMeasure35 gammaMeasure gammaPDF
    rw [integral_withDensity_real_mills (gammaPDFReal (15 / 2) (1 / 2))
      (gammaPDFReal_nonneg (by norm_num) (by norm_num))
      (measurable_gammaPDFReal _ _) (fun v => tTailLower35 v)]
  rw [hchi]
  have hmono : (∫ v : ℝ, Qfun35 v ∂volume) ≤
      ∫ v : ℝ, gammaPDFReal (15 / 2) (1 / 2) v * tTailLower35 v :=
    integral_mono integrable_Qfun35 integrable_gammaTail_integrand_mills
      (fun v => Qfun35_le_integrand v)
  have hsqrt_gt : (387 / 100 : ℝ) < Real.sqrt 15 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hconst_le : (387 / 100 : ℝ) / (4 * (315 / 100) * 135135) ≤
      Real.sqrt 15 / (4 * Real.pi * 135135) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi_le : Real.pi ≤ 315 / 100 := by linarith [Real.pi_lt_d2]
    have hpi_pos : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith [hsqrt_gt]
  have hnum : (1 / 40 : ℝ) ≤
      (387 / 100 : ℝ) / (4 * (315 / 100) * 135135) *
        (2676551236171875 / 228831165184) := by
    norm_num
  have hmul := mul_le_mul_of_nonneg_right hconst_le
    (by positivity : (0 : ℝ) ≤ 2676551236171875 / 228831165184)
  calc (1 / 40 : ℝ)
      ≤ (387 / 100 : ℝ) / (4 * (315 / 100) * 135135) *
          (2676551236171875 / 228831165184) := hnum
    _ ≤ (Real.sqrt 15 / (4 * Real.pi * 135135)) *
          (2676551236171875 / 228831165184) := hmul
    _ = ∫ v : ℝ, Qfun35 v ∂volume := by
        rw [integral_Qfun35_eq]
    _ ≤ ∫ v : ℝ, gammaPDFReal (15 / 2) (1 / 2) v * tTailLower35 v := hmono

private lemma studentT_tail_lower_real :
    (1 / 40 : ℝ) ≤ (studentTMeasure35 15).real (Set.Ioi 2) := by
  let μZ : Measure ℝ := gaussianReal 0 1
  let μV : Measure ℝ := chiSquareMeasure35 15
  let gT : ℝ × ℝ → ℝ := fun p => p.1 / Real.sqrt (p.2 / 15)
  have hgTmeas : Measurable gT := by fun_prop
  have hSmeas : MeasurableSet (gT ⁻¹' Set.Ioi (2 : ℝ)) :=
    measurableSet_Ioi.preimage hgTmeas
  have hmap : (studentTMeasure35 15).real (Set.Ioi 2) =
      (μZ.prod μV).real (gT ⁻¹' Set.Ioi (2 : ℝ)) := by
    unfold studentTMeasure35
    change (Measure.map gT (μZ.prod μV)).real (Set.Ioi (2 : ℝ)) = _
    rw [map_measureReal_apply_of_aemeasurable hgTmeas.aemeasurable measurableSet_Ioi]
  rw [hmap]
  have hprod : μZ.prod μV (gT ⁻¹' Set.Ioi (2 : ℝ)) =
      ∫⁻ v, μZ ((fun z : ℝ => (z, v)) ⁻¹' (gT ⁻¹' Set.Ioi (2 : ℝ))) ∂μV :=
    Measure.prod_apply_symm hSmeas
  have hpoint : ∀ v : ℝ, ENNReal.ofReal (tTailLower35 v) ≤
      μZ ((fun z : ℝ => (z, v)) ⁻¹' (gT ⁻¹' Set.Ioi (2 : ℝ))) := by
    intro v
    by_cases hv : 0 < v
    · have hfun : (fun z : ℝ => (z, v)) ⁻¹' (gT ⁻¹' Set.Ioi (2 : ℝ)) =
          {z : ℝ | 2 < z / Real.sqrt (v / 15)} := by
        ext z
        rfl
      rw [hfun]
      exact gaussian_section_lower v hv
    · unfold tTailLower35
      rw [if_neg hv, ENNReal.ofReal_zero]
      exact bot_le
  have hlin : ENNReal.ofReal (∫ v : ℝ, tTailLower35 v ∂μV) ≤
      μZ.prod μV (gT ⁻¹' Set.Ioi (2 : ℝ)) := by
    rw [hprod, ofReal_integral_eq_lintegral_ofReal tTailLower35_integrable
      (Filter.Eventually.of_forall tTailLower35_nonneg)]
    exact lintegral_mono hpoint
  have hint_nonneg : 0 ≤ ∫ v : ℝ, tTailLower35 v ∂μV :=
    integral_nonneg tTailLower35_nonneg
  have hto : ∫ v : ℝ, tTailLower35 v ∂μV ≤
      (μZ.prod μV).real (gT ⁻¹' Set.Ioi (2 : ℝ)) := by
    rw [measureReal_def]
    have hmono := ENNReal.toReal_mono (measure_ne_top (μZ.prod μV) _) hlin
    simpa [ENNReal.toReal_ofReal hint_nonneg] using hmono
  have hint_lower : (1 / 40 : ℝ) ≤ ∫ v : ℝ, tTailLower35 v ∂μV := by
    simpa [μV] using tTailLower35_integral_lower
  linarith

private instance chiSquare35Measure35_prob_mills : IsProbabilityMeasure (chiSquareMeasure35 15) := by
  unfold chiSquareMeasure35
  exact isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

private instance studentT35_prob_mills : IsProbabilityMeasure (studentTMeasure35 15) := by
  unfold studentTMeasure35
  infer_instance

private lemma cdf_studentT35_two_le :
    cdf (studentTMeasure35 15) 2 ≤ 39 / 40 := by
  rw [cdf_eq_real]
  have hcompl : Set.Iic (2 : ℝ) = (Set.Ioi (2 : ℝ))ᶜ := by
    ext x
    simp [Set.mem_Iic, Set.mem_Ioi]
  rw [hcompl, measureReal_compl (μ := studentTMeasure35 15) measurableSet_Ioi, probReal_univ]
  have htail := studentT_tail_lower_real
  linarith

private lemma studentTQuantile35_ge_two :
    (2 : ℝ) ≤ studentTQuantile35 15 (39 / 40) := by
  have hmem : (2 : ℝ) ∈ {x : ℝ | cdf (studentTMeasure35 15) x ≤ 39 / 40} :=
    cdf_studentT35_two_le
  have hbdd : BddAbove {x : ℝ | cdf (studentTMeasure35 15) x ≤ 39 / 40} :=
    quantileSet_bddAbove (μ := studentTMeasure35 15) (by norm_num)
  unfold studentTQuantile35
  exact le_csSup hbdd hmem

private lemma tObserved35_eq_neg_two : tObserved35 = -2 := by
  unfold tObserved35 tStat35
  norm_num

theorem p3_5_2 : p3_5_2_stmt := by
  refine ⟨tObserved35_eq_neg_two, ?_⟩
  unfold RejectMean13_35
  rw [tObserved35_eq_neg_two]
  have hq := studentTQuantile35_ge_two
  norm_num
  linarith

theorem p3_5 : p3_5_stmt := ⟨p3_5_1, p3_5_2⟩

end

end awesome_exams.ma212.final.y2023_spring.p3_5
