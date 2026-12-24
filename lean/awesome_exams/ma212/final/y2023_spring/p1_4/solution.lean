module

public import awesome_exams.ma212.final.y2023_spring.p1_4.statement
import Mathlib.Probability.CentralLimitTheorem
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter Topology

namespace awesome_exams.ma212.final.y2023_spring.p1_4

public section

private lemma real_withDensity (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfm : Measurable f) {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).real s = ∫ x in s, f x := by
  rw [measureReal_def, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict s)
    (by filter_upwards with x; exact hf x) (hfm.aestronglyMeasurable.restrict)).symm

private lemma integral_withDensity_ofReal_eq (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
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

private lemma exponentialPDFReal_eq (lam : ℝ) (_hlam : 0 < lam) (x : ℝ) :
    exponentialPDFReal lam x = if 0 ≤ x then lam * Real.exp (-(lam * x)) else 0 := by
  unfold exponentialPDFReal gammaPDFReal
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, ite_eq_left hx]
    simp [Real.Gamma_one]
  · rw [ite_eq_right hx, ite_eq_right hx]

private lemma expMeasure_eq_withDensity (lam : ℝ) :
    expMeasure lam = volume.withDensity
      (fun x : ℝ => ENNReal.ofReal (exponentialPDFReal lam x)) := rfl

private lemma expMeasure_integral_eq (lam : ℝ) (hlam : 0 < lam) (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂(expMeasure lam) = ∫ x : ℝ, exponentialPDFReal lam x * g x := by
  rw [expMeasure_eq_withDensity]
  exact integral_withDensity_ofReal_eq (exponentialPDFReal lam)
    (fun x => by rw [exponentialPDFReal_eq lam hlam x]; split_ifs <;> positivity)
    (by fun_prop : Measurable (exponentialPDFReal lam)) g

private lemma integral_id_expMeasure (lam : ℝ) (hlam : 0 < lam) :
    ∫ x : ℝ, x ∂(expMeasure lam) = 1 / lam := by
  rw [expMeasure_integral_eq lam hlam (fun x => x)]
  have hfun : (fun x : ℝ => exponentialPDFReal lam x * x) =
      (Set.Ici (0 : ℝ)).indicator (fun x : ℝ => lam * Real.exp (-(lam * x)) * x) := by
    ext x
    rw [exponentialPDFReal_eq lam hlam x]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, Set.indicator_of_mem hx]
    · rw [ite_eq_right hx, Set.indicator_of_notMem hx, zero_mul]
  rw [hfun, integral_indicator measurableSet_Ici]
  rw [integral_Ici_eq_integral_Ioi]
  have hrewrite : Set.EqOn (fun x : ℝ => lam * Real.exp (-(lam * x)) * x)
      (fun x : ℝ => lam * (x ^ ((2 : ℝ) - 1) * Real.exp (-(lam * x)))) (Set.Ioi 0) := by
    intro x hx
    have hxpos : 0 < x := hx
    dsimp only
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrewrite]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) hlam]
  have hgamma : Real.Gamma (2 : ℝ) = 1 := by norm_num
  rw [hgamma, mul_one, Real.rpow_two, one_div, inv_pow]
  field_simp [hlam.ne']

private lemma integral_sq_expMeasure (lam : ℝ) (hlam : 0 < lam) :
    ∫ x : ℝ, x ^ 2 ∂(expMeasure lam) = 2 / lam ^ 2 := by
  rw [expMeasure_integral_eq lam hlam (fun x => x ^ 2)]
  have hfun : (fun x : ℝ => exponentialPDFReal lam x * x ^ 2) =
      (Set.Ici (0 : ℝ)).indicator (fun x : ℝ => lam * Real.exp (-(lam * x)) * x ^ 2) := by
    ext x
    rw [exponentialPDFReal_eq lam hlam x]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, Set.indicator_of_mem hx]
    · rw [ite_eq_right hx, Set.indicator_of_notMem hx, zero_mul]
  rw [hfun, integral_indicator measurableSet_Ici]
  rw [integral_Ici_eq_integral_Ioi]
  have hrewrite : Set.EqOn (fun x : ℝ => lam * Real.exp (-(lam * x)) * x ^ 2)
      (fun x : ℝ => lam * (x ^ ((3 : ℝ) - 1) * Real.exp (-(lam * x)))) (Set.Ioi 0) := by
    intro x hx
    have hxpos : 0 < x := hx
    dsimp only
    rw [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrewrite]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3) hlam]
  have hgamma : Real.Gamma (3 : ℝ) = 2 := by norm_num
  rw [hgamma]
  have hrpow : (1 / lam) ^ ((3 : ℝ)) = (1 / lam) ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow, one_div, inv_pow]
  field_simp [hlam.ne']

private lemma integrable_sq_expMeasure (lam : ℝ) (hlam : 0 < lam) :
    Integrable (fun x : ℝ => x ^ 2) (expMeasure lam) := by
  rw [expMeasure_eq_withDensity]
  rw [integrable_withDensity_iff (Measurable.ennreal_ofReal (measurable_exponentialPDFReal lam))
      (by filter_upwards with x; exact ENNReal.ofReal_lt_top)]
  have hto : (fun x : ℝ => x ^ 2 * (ENNReal.ofReal (exponentialPDFReal lam x)).toReal) =
      (fun x : ℝ => x ^ 2 * exponentialPDFReal lam x) := by
    ext x
    rw [ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hlam x)]
  rw [hto]
  have hbase : IntegrableOn (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-(lam * x ^ (1 : ℝ))))
      (Set.Ioi 0) volume := by
    simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (s := (2 : ℝ)) (p := (1 : ℝ))
      (b := lam) (by norm_num) zero_lt_one hlam
  have hbase2 : IntegrableOn (fun x : ℝ =>
      lam * (x ^ (2 : ℝ) * Real.exp (-(lam * x ^ (1 : ℝ))))) (Set.Ioi 0) volume :=
    hbase.const_mul lam
  have hEq : Set.EqOn (fun x : ℝ =>
      lam * (x ^ (2 : ℝ) * Real.exp (-(lam * x ^ (1 : ℝ)))))
      (fun x : ℝ => x ^ 2 * exponentialPDFReal lam x) (Set.Ioi 0) := by
    intro x hx
    have hxpos : 0 < x := hx
    dsimp only
    rw [Real.rpow_two, Real.rpow_one, exponentialPDFReal_eq lam hlam x,
      ite_eq_left (le_of_lt hxpos)]
    ring
  have hIoi : IntegrableOn (fun x : ℝ => x ^ 2 * exponentialPDFReal lam x) (Set.Ioi 0) volume :=
    hbase2.congr_fun hEq measurableSet_Ioi
  have hIci : IntegrableOn (fun x : ℝ => x ^ 2 * exponentialPDFReal lam x) (Set.Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
  have hsupp : Function.support (fun x : ℝ => x ^ 2 * exponentialPDFReal lam x) ⊆ Set.Ici (0 : ℝ) := by
    intro x hx
    rw [Set.mem_Ici]
    by_contra h
    have hxneg : x < 0 := lt_of_not_ge h
    rw [Function.mem_support, exponentialPDFReal_eq lam hlam x, ite_eq_right (not_le.mpr hxneg),
      mul_zero] at hx
    exact hx rfl
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hIci

private lemma memLp_id_expMeasure (lam : ℝ) (hlam : 0 < lam) :
    MemLp id 2 (expMeasure lam) := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  simpa using integrable_sq_expMeasure lam hlam

private lemma variance_id_expMeasure (lam : ℝ) (hlam : 0 < lam) :
    variance id (expMeasure lam) = 1 / lam ^ 2 := by
  haveI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hmem := memLp_id_expMeasure lam hlam
  have hv := variance_eq_sub (μ := expMeasure lam) hmem
  rw [hv]
  have hsq : ∫ x : ℝ, (id ^ 2) x ∂(expMeasure lam) =
      ∫ x : ℝ, x ^ 2 ∂(expMeasure lam) := by
    congr 1
  rw [hsq, integral_sq_expMeasure lam hlam]
  simp only [id_eq]
  rw [integral_id_expMeasure lam hlam]
  field_simp [hlam.ne']
  ring


private lemma pointwise_scale_eq (lam : ℝ) (hlam : 0 < lam) (n : ℕ) (S : ℝ) {
    μ : ℝ} (hμ : μ = 1 / lam) :
    lam * ((Real.sqrt (n : ℝ))⁻¹ * (S - (n : ℝ) * μ)) =
      (lam * S - (n : ℝ)) / Real.sqrt (n : ℝ) := by
  subst μ
  by_cases hs : Real.sqrt (n : ℝ) = 0
  · simp [hs]
  · field_simp [hs, hlam.ne']

theorem p1_4 : p1_4_stmt := by
  intro Ω _ P _ lam hlam X hLaw hIndep
  have hMean0 : ∫ ω : Ω, X 0 ω ∂P = 1 / lam := by
    rw [(hLaw 0).integral_eq]
    exact integral_id_expMeasure lam hlam
  have hVar0 : variance (X 0) P = 1 / lam ^ 2 := by
    rw [(hLaw 0).variance_eq]
    exact variance_id_expMeasure lam hlam
  have hX0mem : MemLp (X 0) 2 P :=
    (hLaw 0).memLp (memLp_id_expMeasure lam hlam)
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := by
    intro i
    exact ⟨(hLaw i).aemeasurable, (hLaw 0).aemeasurable, by
      rw [(hLaw i).map_eq, (hLaw 0).map_eq]⟩
  let v : NNReal := variance (X 0) P |>.toNNReal
  have hYlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hT := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := P)
    (P' := gaussianReal 0 v) (X := X) (Y := id) hYlaw hX0mem hIndep hident
  rw [hMean0] at hT


  let g : ℝ → ℝ := fun x => lam * x
  have hg : Continuous g := by fun_prop
  let F : ℕ → Ω → ℝ := fun n ω => (Real.sqrt (n : ℝ))⁻¹ *
      (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * (1 / lam))
  have hF : ∀ n : ℕ, AEMeasurable (F n) P := by
    intro n
    exact hT.forall_aemeasurable n
  let νs : ℕ → ProbabilityMeasure ℝ := fun n => ⟨P.map (F n), inferInstance⟩
  let νlim : ProbabilityMeasure ℝ := ⟨(gaussianReal 0 v).map id, inferInstance⟩
  have hTtend : Tendsto νs atTop (𝓝 νlim) := by
    simpa [νs, νlim, F] using hT.tendsto
  have hcont : Tendsto (fun n => (νs n).map g) atTop (𝓝 (νlim.map g)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous νs νlim hTtend hg
  have hseq : ∀ n : ℕ, (νs n).map g =
      (⟨P.map (fun ω : Ω => expStat14 lam X n ω), inferInstance⟩ : ProbabilityMeasure ℝ) := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map g (P.map (F n)) = P.map (fun ω : Ω => expStat14 lam X n ω)
    rw [AEMeasurable.map_map_of_aemeasurable (hg.measurable.aemeasurable) (hF n)]
    apply Measure.map_congr
    filter_upwards with ω
    exact pointwise_scale_eq lam hlam n (∑ k ∈ Finset.range n, X k ω) (μ := 1 / lam) rfl
  have hv : v = Real.toNNReal (1 / lam ^ 2) := by
    simp [v, hVar0]
  have hvprod : (NNReal.mk (lam ^ 2) (sq_nonneg lam) : NNReal) * v = 1 := by
    rw [hv]
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one,
      Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 1 / lam ^ 2)]
    field_simp [hlam.ne']
  have hlim : νlim.map g =
      (⟨(gaussianReal 0 1).map id, inferInstance⟩ : ProbabilityMeasure ℝ) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map (fun x : ℝ => lam * x) ((gaussianReal 0 v).map id) =
      Measure.map id (gaussianReal 0 1)
    rw [Measure.map_id, gaussianReal_map_const_mul lam, Measure.map_id]
    rw [hvprod]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold expStat14
    have hS : AEMeasurable (fun ω : Ω => ∑ k ∈ Finset.range n, X k ω) P :=
      Finset.aemeasurable_fun_sum _ (fun k _ => (hLaw k).aemeasurable)
    exact ((hS.const_mul lam).sub_const ((n : ℝ))).div_const _
  · exact measurable_id.aemeasurable
  · rw [hlim] at hcont
    refine Filter.Tendsto.congr' ?_ hcont
    filter_upwards with n
    exact hseq n

end

end awesome_exams.ma212.final.y2023_spring.p1_4
