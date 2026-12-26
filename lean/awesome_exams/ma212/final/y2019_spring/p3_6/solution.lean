module

public import awesome_exams.ma212.final.y2019_spring.p3_6.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.NormNum.RealSqrt
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2019_spring.p3_6

open MeasureTheory ProbabilityTheory
open scoped NNReal

public section

private lemma measurable_sampleMean36 (n : ℕ) : Measurable (sampleMean36 n) := by
  unfold sampleMean36
  have hsum : Measurable (fun x : Fin n → ℝ => ∑ i : Fin n, x i) := by
    refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) ?_
    intro i _
    exact measurable_pi_apply i
  exact measurable_const.mul hsum

private lemma measurable_sampleVar36 (n : ℕ) : Measurable (sampleVar36 n) := by
  unfold sampleVar36
  have hsum : Measurable
      (fun x : Fin n → ℝ => ∑ i : Fin n, (x i - sampleMean36 n x) ^ 2) := by
    refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) ?_
    intro i _
    exact ((measurable_pi_apply i).sub (measurable_sampleMean36 n)).pow_const 2
  exact measurable_const.mul hsum

private lemma measurable_sampleSd36 (n : ℕ) : Measurable (sampleSd36 n) := by
  unfold sampleSd36
  exact Real.continuous_sqrt.measurable.comp (measurable_sampleVar36 n)

private lemma measurable_meanPivot36 (n : ℕ) (μ0 : ℝ) :
    Measurable (meanPivot36 n μ0) := by
  unfold meanPivot36 tStat36
  exact ((measurable_sampleMean36 n).sub measurable_const).div
    ((measurable_sampleSd36 n).div measurable_const)

private lemma tPDF36_neg (ν x : ℝ) : tPDF36 ν (-x) = tPDF36 ν x := by
  unfold tPDF36
  rw [neg_sq]

private lemma tPDF36_pos {ν : ℝ} (hν : 0 < ν) (x : ℝ) : 0 < tPDF36 ν x := by
  unfold tPDF36
  have h1 : 0 < Real.Gamma ((ν + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.sqrt (ν * Real.pi) := Real.sqrt_pos.mpr (mul_pos hν Real.pi_pos)
  have h3 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < 1 + x ^ 2 / ν := by
    have hsq : 0 ≤ x ^ 2 / ν := div_nonneg (sq_nonneg x) hν.le
    linarith
  exact mul_pos (div_pos h1 (mul_pos h2 h3)) (Real.rpow_pos_of_pos h4 _)

private lemma tPDF36_measurable (ν : ℝ) : Measurable (tPDF36 ν) := by
  unfold tPDF36
  refine measurable_const.mul ?_
  have hbase : Measurable (fun x : ℝ => 1 + x ^ 2 / ν) :=
    measurable_const.add ((measurable_id.pow_const 2).div_const ν)
  exact hbase.pow_const (-(ν + 1) / 2)

private lemma tMeasure36_map_neg (ν : ℝ) :
    (tMeasure36 ν).map (fun x : ℝ => -x) = tMeasure36 ν := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs]
  unfold tMeasure36
  rw [withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (fun x : ℝ => -x) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hchg := hmp.setLIntegral_comp_preimage_emb hemb
    (fun x : ℝ => ENNReal.ofReal (tPDF36 ν x)) s
  rw [← hchg]
  refine setLIntegral_congr_fun (measurable_neg hs) (fun x _ => ?_)
  simp only [tPDF36_neg]

private lemma tMeasure36_nullSingleton (ν : ℝ) :
    NullSingletonClass (tMeasure36 ν) := by
  refine ⟨fun x => ?_⟩
  have hac : tMeasure36 ν ≪ volume := withDensity_absolutelyContinuous _ _
  exact hac (Real.volume_singleton)

private lemma tMeasure36_Ioo_pos {ν a b : ℝ} (hν : 0 < ν) (hab : a < b) :
    0 < tMeasure36 ν (Set.Ioo a b) := by
  unfold tMeasure36
  rw [withDensity_apply _ measurableSet_Ioo]
  rw [pos_iff_ne_zero]
  intro hzero
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (tPDF36 ν x)) :=
    ENNReal.measurable_ofReal.comp (tPDF36_measurable ν)
  have hae : (fun x : ℝ => ENNReal.ofReal (tPDF36 ν x)) =ᵐ[volume.restrict (Set.Ioo a b)] 0 :=
    (lintegral_eq_zero_iff hmeas).mp hzero
  have hpos_all : ∀ x : ℝ, ENNReal.ofReal (tPDF36 ν x) ≠ 0 := fun x =>
    ne_of_gt (ENNReal.ofReal_pos.mpr (tPDF36_pos hν x))
  have hvol_zero : volume.restrict (Set.Ioo a b) Set.univ = 0 := by
    have hmem : ∀ᵐ x ∂(volume.restrict (Set.Ioo a b)), False := by
      filter_upwards [hae] with x hx
      exact hpos_all x hx
    exact measure_mono_null (fun x _ => by simp) (ae_iff.mp hmem)
  rw [Measure.restrict_apply_univ] at hvol_zero
  have hvol_pos : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (ne_of_gt hvol_pos) hvol_zero

private lemma tMeasure36_isProbability_of_law {v : ℝ≥0}
    (hlaw : HasMeanPivotLaw36 36 70 v) :
    IsProbabilityMeasure (tMeasure36 35) := by
  have hlaw' : Measure.map (meanPivot36 36 70) (normalSampleLaw36 36 70 v) = tMeasure36 35 := by
    unfold HasMeanPivotLaw36 at hlaw
    norm_num at hlaw
    exact hlaw
  rw [← hlaw']
  haveI : IsProbabilityMeasure (normalSampleLaw36 36 70 v) := by
    unfold normalSampleLaw36
    infer_instance
  exact ⟨by
    rw [Measure.map_apply (measurable_meanPivot36 36 70) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private lemma tMeasure36_real_Iio_neg (ν a : ℝ) :
    (tMeasure36 ν).real (Set.Iio (-a)) = (tMeasure36 ν).real (Set.Ioi a) := by
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi a = Set.Iio (-a) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  calc
    (tMeasure36 ν).real (Set.Iio (-a))
        = (tMeasure36 ν).real ((fun x : ℝ => -x) ⁻¹' Set.Ioi a) := by rw [hpre]
    _ = ((tMeasure36 ν).map (fun x : ℝ => -x)).real (Set.Ioi a) :=
        (MeasureTheory.map_measureReal_apply measurable_neg measurableSet_Ioi).symm
    _ = (tMeasure36 ν).real (Set.Ioi a) := by rw [tMeasure36_map_neg]

private lemma tMeasure36_real_Iic_zero (ν : ℝ)
    (hprob : IsProbabilityMeasure (tMeasure36 ν)) :
    (tMeasure36 ν).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
  haveI : IsProbabilityMeasure (tMeasure36 ν) := hprob
  haveI : NullSingletonClass (tMeasure36 ν) := tMeasure36_nullSingleton ν
  have htot := measureReal_add_measureReal_compl
    (μ := tMeasure36 ν) (s := Set.Iic (0 : ℝ)) measurableSet_Iic
  rw [Set.compl_Iic, probReal_univ] at htot
  have hio : (tMeasure36 ν).real (Set.Iio (0 : ℝ)) = (tMeasure36 ν).real (Set.Iic (0 : ℝ)) :=
    measureReal_congr MeasureTheory.Iio_ae_eq_Iic
  have hsym :
      (tMeasure36 ν).real (Set.Iio (0 : ℝ)) = (tMeasure36 ν).real (Set.Ioi (0 : ℝ)) := by
    simpa using tMeasure36_real_Iio_neg ν 0
  linarith

private lemma tMeasure36_twoSided_of_lowerQuantile {ν α c : ℝ}
    (hprob : IsProbabilityMeasure (tMeasure36 ν))
    (hα0 : 0 < α) (hα1 : α < 1)
    (hc : IsLowerQuantileT ν (1 - α / 2) c) :
    IsTwoSidedCriticalT ν α c ∧ (tMeasure36 ν).real {u : ℝ | c ≤ |u|} = α := by
  haveI : IsProbabilityMeasure (tMeasure36 ν) := hprob
  haveI : NullSingletonClass (tMeasure36 ν) := tMeasure36_nullSingleton ν
  have hIic : (tMeasure36 ν).real (Set.Iic c) = 1 - α / 2 := by
    rw [measureReal_def, hc, ENNReal.toReal_ofReal (by linarith)]
  have hcpos : 0 < c := by
    by_contra hnot
    have hle : c ≤ 0 := le_of_not_gt hnot
    have hsub : Set.Iic c ⊆ Set.Iic (0 : ℝ) := fun x hx => le_trans hx hle
    have hmono := measureReal_mono (μ := tMeasure36 ν) hsub
    rw [hIic, tMeasure36_real_Iic_zero ν hprob] at hmono
    linarith
  have hIoi : (tMeasure36 ν).real (Set.Ioi c) = α / 2 := by
    have htot := measureReal_add_measureReal_compl
      (μ := tMeasure36 ν) (s := Set.Iic c) measurableSet_Iic
    rw [Set.compl_Iic, probReal_univ, hIic] at htot
    linarith
  have hIio_neg : (tMeasure36 ν).real (Set.Iio (-c)) = α / 2 := by
    rw [tMeasure36_real_Iio_neg, hIoi]
  have hunion : Set.Iic c = Set.Iio (-c) ∪ Set.Icc (-c) c := by
    ext u
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    constructor
    · intro h
      by_cases hu : u < -c
      · exact Or.inl hu
      · exact Or.inr ⟨le_of_not_gt hu, h⟩
    · rintro (h | h)
      · linarith
      · exact h.2
  have hdisj : Disjoint (Set.Iio (-c)) (Set.Icc (-c) c) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    simp only [Set.mem_Iio, Set.mem_Icc] at h1 h2
    linarith
  have hIcc_eq : {u : ℝ | |u| ≤ c} = Set.Icc (-c) c := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  have hsum := measureReal_union (μ := tMeasure36 ν) hdisj measurableSet_Icc
  rw [← hunion, hIic, hIio_neg] at hsum
  have hIcc : (tMeasure36 ν).real {u : ℝ | |u| ≤ c} = 1 - α := by
    rw [hIcc_eq]
    linarith
  have hgt_set : {u : ℝ | c < |u|} = {u : ℝ | |u| ≤ c}ᶜ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  have hmeas_le : MeasurableSet {u : ℝ | |u| ≤ c} := by
    rw [hIcc_eq]
    exact measurableSet_Icc
  have hgt : (tMeasure36 ν).real {u : ℝ | c < |u|} = α := by
    have htot := measureReal_add_measureReal_compl (μ := tMeasure36 ν) hmeas_le
    rw [probReal_univ, hIcc, ← hgt_set] at htot
    linarith
  have hge_union : {u : ℝ | c ≤ |u|} = {u : ℝ | c < |u|} ∪ ({-c, c} : Set ℝ) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases lt_or_eq_of_le h with hlt | heq
      · exact Or.inl hlt
      · rcases eq_or_eq_neg_of_abs_eq heq.symm with rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
    · rintro (hlt | rfl | rfl)
      · exact hlt.le
      · rw [abs_neg, abs_of_pos hcpos]
      · rw [abs_of_pos hcpos]
  have hge_disj : Disjoint {u : ℝ | c < |u|} ({-c, c} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    simp only [Set.mem_ofPred_eq] at h1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
    rcases h2 with rfl | rfl
    · rw [abs_neg, abs_of_pos hcpos] at h1; linarith
    · rw [abs_of_pos hcpos] at h1; linarith
  have hpair_zero : (tMeasure36 ν).real ({-c, c} : Set ℝ) = 0 := by
    have hpair_meas : tMeasure36 ν ({-c, c} : Set ℝ) = 0 := by
      have hsub : ({-c, c} : Set ℝ) = {-c} ∪ {c} := by ext x; simp [or_comm]
      rw [hsub]
      exact measure_union_null (measure_singleton (-c)) (measure_singleton c)
    rw [measureReal_def, hpair_meas, ENNReal.toReal_zero]
  have hpair_mset : MeasurableSet ({-c, c} : Set ℝ) :=
    (measurableSet_singleton (-c)).union (measurableSet_singleton c)
  have hge : (tMeasure36 ν).real {u : ℝ | c ≤ |u|} = α := by
    rw [hge_union, measureReal_union hge_disj hpair_mset, hgt, hpair_zero, add_zero]
  exact ⟨⟨hcpos, hIcc⟩, hge⟩

private lemma tMeasure36_critical_unique {ν α c₁ c₂ : ℝ}
    (hν : 0 < ν)
    (hprob : IsProbabilityMeasure (tMeasure36 ν))
    (h₁ : IsTwoSidedCriticalT ν α c₁)
    (h₂ : IsTwoSidedCriticalT ν α c₂) :
    c₁ = c₂ := by
  haveI : IsProbabilityMeasure (tMeasure36 ν) := hprob
  rcases h₁ with ⟨hc₁, hp₁⟩
  rcases h₂ with ⟨hc₂, hp₂⟩
  have hstrict : ∀ {a b : ℝ}, 0 < a → a < b →
      (tMeasure36 ν).real {u : ℝ | |u| ≤ a} < (tMeasure36 ν).real {u : ℝ | |u| ≤ b} := by
    intro a b ha hab
    have hsub : {u : ℝ | |u| ≤ a} ⊆ {u : ℝ | |u| ≤ b} := fun u hu => le_trans hu hab.le
    have hIoo_sub : Set.Ioo a b ⊆ {u : ℝ | |u| ≤ b} \ {u : ℝ | |u| ≤ a} := by
      intro u hu
      simp only [Set.mem_Ioo] at hu
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le]
      have hub : 0 < u := lt_trans ha hu.1
      rw [abs_of_pos hub]
      exact ⟨hu.2.le, hu.1⟩
    have hIoo_pos : 0 < (tMeasure36 ν).real (Set.Ioo a b) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (ne_of_gt (tMeasure36_Ioo_pos hν hab)) (measure_ne_top _ _)
    have hdiff_pos : 0 < (tMeasure36 ν).real ({u : ℝ | |u| ≤ b} \ {u : ℝ | |u| ≤ a}) := by
      have hle := measureReal_mono (μ := tMeasure36 ν) hIoo_sub
      linarith
    have hmeas_a : MeasurableSet {u : ℝ | |u| ≤ a} := by
      have : {u : ℝ | |u| ≤ a} = Set.Icc (-a) a := by
        ext u; simp [abs_le]
      rw [this]
      exact measurableSet_Icc
    have hdiff := measureReal_sdiff (μ := tMeasure36 ν) hsub hmeas_a
    linarith
  rcases lt_trichotomy c₁ c₂ with hlt | heq | hgt
  · have := hstrict hc₁ hlt; linarith
  · exact heq
  · have := hstrict hc₂ hgt; linarith

theorem p3_6 : p3_6_stmt := by
  intro v c _hv hlaw hc hcapprox
  have hprob : IsProbabilityMeasure (tMeasure36 35) :=
    tMeasure36_isProbability_of_law hlaw
  have hc_alt : IsLowerQuantileT 35 (1 - (1 / 20 : ℝ) / 2) c := by
    have hval : (1 - (1 / 20 : ℝ) / 2) = 39 / 40 := by norm_num
    rwa [hval]
  rcases tMeasure36_twoSided_of_lowerQuantile hprob
      (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1) hc_alt with
    ⟨hcrit, htail⟩
  have ht : tStat36 (133 / 2) 15 36 70 = -(7 / 5) := by
    unfold tStat36
    norm_num
  have hcgt : (7 / 5 : ℝ) < c := by
    rw [abs_lt] at hcapprox
    linarith
  have htabs : |tStat36 (133 / 2) 15 36 70| < c := by
    rw [ht, abs_neg]
    norm_num
    exact hcgt
  have htype1 : (normalSampleLaw36 36 70 v).real
      {x : Fin 36 → ℝ | c ≤ |meanPivot36 36 70 x|} = 1 / 20 := by
    have hlaw' : Measure.map (meanPivot36 36 70) (normalSampleLaw36 36 70 v) = tMeasure36 35 := by
      unfold HasMeanPivotLaw36 at hlaw
      norm_num at hlaw
      exact hlaw
    have hpre : {x : Fin 36 → ℝ | c ≤ |meanPivot36 36 70 x|} =
        meanPivot36 36 70 ⁻¹' {u : ℝ | c ≤ |u|} := rfl
    have hmeas_tail : MeasurableSet {u : ℝ | c ≤ |u|} := by
      have : {u : ℝ | c ≤ |u|} = Set.Iic (-c) ∪ Set.Ici c := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
        constructor
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl (by linarith)
        · rintro (h | h)
          · exact Or.inr (by linarith)
          · exact Or.inl h
      rw [this]
      exact measurableSet_Iic.union measurableSet_Ici
    rw [hpre, ← MeasureTheory.map_measureReal_apply (measurable_meanPivot36 36 70) hmeas_tail,
      hlaw', htail]
  have hcrit' : IsTwoSidedCriticalT ((36 : ℝ) - 1) (1 / 20) c := by
    norm_num
    exact hcrit
  have haccept : TwoSidedMeanTestAccepts 36 70 (133 / 2) 15 (1 / 20) :=
    ⟨c, hcrit', htabs⟩
  have hnot_reject : ¬ TwoSidedMeanTestRejects 36 70 (133 / 2) 15 (1 / 20) := by
    rintro ⟨c', hc', hcle⟩
    have hc'35 : IsTwoSidedCriticalT 35 (1 / 20) c' := by
      norm_num at hc'
      exact hc'
    have heq : c' = c :=
      tMeasure36_critical_unique (by norm_num : (0 : ℝ) < 35) hprob hc'35 hcrit
    rw [heq] at hcle
    linarith
  exact ⟨ht, hcrit, htype1, htabs, haccept, hnot_reject⟩

end

end awesome_exams.ma212.final.y2019_spring.p3_6
