module

public import awesome_exams.ma212.final.y2020_spring.p3_5.statement
import awesome_exams.ma212.sampling
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2020_spring.p3_5

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma measurable_rpow_const_real (q : ℝ) : Measurable (fun x : ℝ => Real.rpow x q) := by
  apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
  change ContinuousOn (fun x : ℝ => x ^ q) ({0} : Set ℝ)ᶜ
  exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl hx)

private lemma measurable_studentTDensity35 (ν : ℕ) :
    Measurable (fun x : ℝ => studentTDensity35 ν x) := by
  have hbase : Measurable (fun x : ℝ => 1 + x ^ 2 / (ν : ℝ)) := by fun_prop
  have hpow : Measurable (fun x : ℝ =>
      Real.rpow (1 + x ^ 2 / (ν : ℝ)) (-(((ν : ℝ) + 1) / 2))) :=
    (measurable_rpow_const_real (-(((ν : ℝ) + 1) / 2))).comp hbase
  unfold studentTDensity35
  exact measurable_const.mul hpow

private lemma studentTDensity35_pos {ν : ℕ} (hν : 0 < ν) (x : ℝ) :
    0 < studentTDensity35 ν x := by
  have hnuR : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
  have hGamma1 : 0 < Real.Gamma (((ν : ℝ) + 1) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hGamma2 : 0 < Real.Gamma ((ν : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hsqrt : 0 < Real.sqrt ((ν : ℝ) * Real.pi) :=
    Real.sqrt_pos_of_pos (mul_pos hnuR Real.pi_pos)
  have hbase : 0 < 1 + x ^ 2 / (ν : ℝ) := by
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hdiv : 0 ≤ x ^ 2 / (ν : ℝ) := div_nonneg hx2 hnuR.le
    linarith
  have hpow : 0 < Real.rpow (1 + x ^ 2 / (ν : ℝ)) (-(((ν : ℝ) + 1) / 2)) :=
    Real.rpow_pos_of_pos hbase _
  unfold studentTDensity35
  exact mul_pos (div_pos hGamma1 (mul_pos hsqrt hGamma2)) hpow

private lemma studentTDensity35_nonneg {ν : ℕ} (hν : 0 < ν) (x : ℝ) :
    0 ≤ studentTDensity35 ν x := (studentTDensity35_pos hν x).le

private lemma studentTDensity35_even (ν : ℕ) (x : ℝ) :
    studentTDensity35 ν (-x) = studentTDensity35 ν x := by
  unfold studentTDensity35
  have hsq : (-x) ^ 2 = x ^ 2 := by ring
  rw [hsq]

private lemma withDensity_singleton_zero (f : ℝ → ℝ≥0∞) (x : ℝ) :
    (volume.withDensity f) {x} = 0 := by
  rw [withDensity_apply _ (measurableSet_singleton x)]
  have hzero : volume.restrict ({x} : Set ℝ) = 0 := by
    rw [Measure.restrict_eq_zero]
    simp
  change (∫⁻ a, f a ∂(volume.restrict ({x} : Set ℝ))) = 0
  rw [hzero, lintegral_zero_measure]

private lemma withDensity_singleton_zero_real (f : ℝ → ℝ≥0∞) (x : ℝ) :
    (volume.withDensity f).real {x} = 0 := by
  rw [Measure.real, withDensity_singleton_zero f x]
  simp

private lemma withDensity_real_eq_zero_of_eq_zero (f : ℝ → ℝ≥0∞) (x : ℝ) :
    (volume.withDensity f).real {x} = 0 := withDensity_singleton_zero_real f x

private lemma map_neg_withDensity_of_even {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (heven : ∀ x, f (-x) = f x) :
    (volume.withDensity f).map (fun x : ℝ => -x) = volume.withDensity f := by
  haveI : (volume : Measure ℝ).IsNegInvariant := by infer_instance
  have hvol : Measure.map (fun x : ℝ => -x) (volume : Measure ℝ) = volume :=
    Measure.map_neg_eq_self volume
  refine Measure.ext (fun A hA => ?_)
  rw [MeasureTheory.Measure.map_apply measurable_neg hA]
  rw [withDensity_apply _ (hA.preimage measurable_neg)]
  rw [withDensity_apply _ hA]
  rw [← lintegral_indicator hA, ← lintegral_indicator (hA.preimage measurable_neg)]
  have h := lintegral_map (μ := volume)
    (f := A.indicator f) (g := fun x : ℝ => -x)
    (hf.indicator hA) measurable_neg
  have hRHS : (fun x : ℝ => (A.indicator f) (-x)) =
      ((fun x : ℝ => -x) ⁻¹' A).indicator f := by
    funext x
    by_cases hx : -x ∈ A
    · have hx' : x ∈ (fun x : ℝ => -x) ⁻¹' A := hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', heven x]
    · have hx' : x ∉ (fun x : ℝ => -x) ⁻¹' A := hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [hvol] at h
  rw [hRHS] at h
  exact h.symm

private lemma studentTMeasure35_symm (ν : ℕ) (hν : 0 < ν) :
    (studentTMeasure35 ν).map (fun x : ℝ => -x) = studentTMeasure35 ν := by
  unfold studentTMeasure35
  apply map_neg_withDensity_of_even
  · exact ENNReal.measurable_ofReal.comp (measurable_studentTDensity35 ν)
  · intro x
    rw [ENNReal.ofReal_eq_ofReal_iff (studentTDensity35_nonneg hν (-x))
      (studentTDensity35_nonneg hν x)]
    exact studentTDensity35_even ν x

private lemma studentTMeasure35_real_neg_preimage (ν : ℕ) (hν : 0 < ν)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (studentTMeasure35 ν).real ((fun x : ℝ => -x) ⁻¹' A) =
      (studentTMeasure35 ν).real A := by
  rw [← map_measureReal_apply measurable_neg hA, studentTMeasure35_symm ν hν]

private lemma studentTMeasure35_real_singleton_zero (ν : ℕ) :
    (studentTMeasure35 ν).real {0} = 0 := by
  unfold studentTMeasure35
  exact withDensity_singleton_zero_real _ 0

private lemma sqrt_sampleVar35 : Real.sqrt sampleVar35 = 4 / 10 := by
  have hsq : (4 / 10 : ℝ) ^ 2 = sampleVar35 := by
    unfold sampleVar35
    norm_num
  rw [← hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 10)]

private lemma sqrt_sixteen : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by
  rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]

private lemma confidenceInterval35_eq_Icc (q_t : ℝ) :
    confidenceInterval35 sampleSize35 xbar35 (Real.sqrt sampleVar35) q_t =
      Set.Icc (xbar35 - q_t / 10) (xbar35 + q_t / 10) := by
  have hcoef : q_t * Real.sqrt sampleVar35 / Real.sqrt (sampleSize35 : ℝ) =
      q_t / 10 := by
    rw [sqrt_sampleVar35]
    unfold sampleSize35
    rw [sqrt_sixteen]
    ring_nf
  ext ν
  simp only [confidenceInterval35, Set.mem_ofPred_eq, Set.mem_Icc, hcoef, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma confidenceInterval35_table_val :
    confidenceInterval35 sampleSize35 xbar35 (Real.sqrt sampleVar35) (2132 / 1000) =
      Set.Icc (97868 / 10000) (102132 / 10000) := by
  rw [confidenceInterval35_eq_Icc]
  unfold xbar35
  norm_num

private lemma confidenceInterval35_endpoints_envelope {q_t : ℝ}
    (happrox : |q_t - 2132 / 1000| ≤ 1 / 1000) :
    (xbar35 - q_t / 10 ∈ Set.Icc (97867 / 10000) (97869 / 10000)) ∧
      (xbar35 + q_t / 10 ∈ Set.Icc (102131 / 10000) (102133 / 10000)) := by
  have hbounds := abs_le.mp happrox
  unfold xbar35
  simp only [Set.mem_Icc]
  constructor <;> constructor <;> linarith [hbounds.1, hbounds.2]

private lemma studentTMeasure35_real_Iic_zero
    (hprob : IsProbabilityMeasure (studentTMeasure35 15)) :
    (studentTMeasure35 15).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
  haveI := hprob
  have hdecomp : Set.Iic (0 : ℝ) = Set.Iio (0 : ℝ) ∪ ({0} : Set ℝ) := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases h0 : x = 0
      · exact Or.inr h0
      · exact Or.inl (lt_of_le_of_ne hx h0)
    · rintro (h | h)
      · linarith
      · linarith [h]
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro x hx hx0
    simp only [Set.mem_Iio] at hx
    simp only [Set.mem_singleton_iff] at hx0
    linarith
  have hmeas0 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have hrealIic : (studentTMeasure35 15).real (Set.Iic (0 : ℝ)) =
      (studentTMeasure35 15).real (Set.Iio (0 : ℝ)) := by
    rw [hdecomp, measureReal_union hdisj hmeas0, studentTMeasure35_real_singleton_zero 15]
    ring
  have hsymmIio : (studentTMeasure35 15).real (Set.Iio (0 : ℝ)) =
      (studentTMeasure35 15).real (Set.Ioi (0 : ℝ)) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    have h := studentTMeasure35_real_neg_preimage 15 (by norm_num : (0 : ℕ) < 15)
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))
    rw [hpre] at h
    exact h
  have hcomplIoi : (studentTMeasure35 15).real (Set.Ioi (0 : ℝ)) =
      1 - (studentTMeasure35 15).real (Set.Iic (0 : ℝ)) := by
    have hcomp : Set.Ioi (0 : ℝ) = (Set.Iic (0 : ℝ))ᶜ := by ext x; simp
    rw [hcomp, measureReal_compl measurableSet_Iic, probReal_univ]
  linarith

private lemma studentTMeasure35_Icc_quantile {q_t : ℝ}
    (hprob : IsProbabilityMeasure (studentTMeasure35 15))
    (hq : IsQuantile (studentTMeasure35 15) (39 / 40) q_t) :
    0 < q_t ∧ (studentTMeasure35 15).real (Set.Icc (-q_t) q_t) = 19 / 20 := by
  haveI := hprob
  have hqic : (studentTMeasure35 15).real (Set.Iic q_t) = 39 / 40 := hq.1
  have hqpos : 0 < q_t := by
    by_contra hnot
    have hle : q_t ≤ 0 := le_of_not_gt hnot
    have hmono : (studentTMeasure35 15).real (Set.Iic q_t) ≤
        (studentTMeasure35 15).real (Set.Iic (0 : ℝ)) :=
      measureReal_mono (μ := studentTMeasure35 15)
        (by intro x hx; simp only [Set.mem_Iic] at hx ⊢; linarith)
        (measure_ne_top _ _)
    rw [hqic, studentTMeasure35_real_Iic_zero hprob] at hmono
    norm_num at hmono
  have hIio_eq : (studentTMeasure35 15).real (Set.Iio (-q_t)) =
      (studentTMeasure35 15).real (Set.Ioi q_t) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi q_t = Set.Iio (-q_t) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    have h := studentTMeasure35_real_neg_preimage 15 (by norm_num : (0 : ℕ) < 15)
      (measurableSet_Ioi : MeasurableSet (Set.Ioi q_t))
    rw [hpre] at h
    exact h
  have hIoi : (studentTMeasure35 15).real (Set.Ioi q_t) = 1 / 40 := by
    have hcomp : Set.Ioi q_t = (Set.Iic q_t)ᶜ := by ext x; simp
    rw [hcomp, measureReal_compl measurableSet_Iic, probReal_univ, hqic]
    norm_num
  have hIio : (studentTMeasure35 15).real (Set.Iio (-q_t)) = 1 / 40 := by
    rw [hIio_eq, hIoi]
  have hsub : Set.Iio (-q_t) ⊆ Set.Iic q_t := by
    intro x hx
    simp only [Set.mem_Iio, Set.mem_Iic] at hx ⊢
    linarith [hqpos]
  have hsdiff : Set.Iic q_t \ Set.Iio (-q_t) = Set.Icc (-q_t) q_t :=
    Set.Iic_sdiff_Iio
  have hs := measureReal_sdiff (μ := studentTMeasure35 15) hsub measurableSet_Iio
    (measure_ne_top _ _)
  rw [hsdiff, hqic, hIio] at hs
  refine ⟨hqpos, ?_⟩
  linarith

private lemma sampleVariance35_null_measure {μ σ2 : ℝ} (hσ2 : 0 < σ2) :
    (normalSample35 16 μ σ2).real {x : Fin 16 → ℝ | sampleVariance35 16 x = 0} = 0 := by
  let v : NNReal := Real.toNNReal σ2
  have hv : v ≠ 0 := by
    have hpos : 0 < v := by
      dsimp [v]
      exact Real.toNNReal_pos.mpr hσ2
    exact ne_of_gt hpos
  let μseq : Fin 16 → Measure ℝ := fun _ => gaussianReal μ v
  let rest : Measure (Fin 15 → ℝ) :=
    Measure.pi (fun _ : Fin 15 => gaussianReal μ v)
  haveI : IsProbabilityMeasure (gaussianReal μ v) := inferInstance
  haveI : IsProbabilityMeasure rest := by
    dsimp [rest]
    infer_instance
  haveI : NullSingletonClass (gaussianReal μ v) :=
    nullSingletonClass_gaussianReal hv
  let i0 : Fin 16 := ⟨0, by norm_num⟩
  let i1 : Fin 16 := ⟨1, by norm_num⟩
  let e : (Fin 16 → ℝ) ≃ᵐ (ℝ × (Fin 15 → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 16 => ℝ) i0
  let j0 : Fin 15 := ⟨0, by norm_num⟩
  let Dprod : Set (ℝ × (Fin 15 → ℝ)) := {p | p.1 = p.2 j0}
  have hDprod_meas : MeasurableSet Dprod := by
    dsimp [Dprod]
    measurability
  have hzero_fiber : ∀ a : ℝ, rest (Prod.mk a ⁻¹' Dprod) = 0 := by
    intro a
    have hset : Prod.mk a ⁻¹' Dprod = {b : Fin 15 → ℝ | b j0 = a} := by
      ext b
      simp only [Set.mem_preimage, Dprod, Set.mem_ofPred_eq]
      exact eq_comm
    rw [hset]
    exact Measure.pi_hyperplane (fun _ : Fin 15 => gaussianReal μ v) j0 a
  have hDprod_zero : (gaussianReal μ v).prod rest Dprod = 0 := by
    rw [Measure.prod_apply hDprod_meas]
    simp_rw [hzero_fiber]
    simp
  have hDpre : {x : Fin 16 → ℝ | x i0 = x i1} = e ⁻¹' Dprod := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Dprod]
    have happ : e x = (x i0, fun j : Fin 15 => x (Fin.succAbove i0 j)) := by
      dsimp [e, i0]
      rw [MeasurableEquiv.piFinSuccAbove_apply]
      ext
      · simp [Fin.insertNthEquiv]
      · simp [Fin.insertNthEquiv, Fin.tail]
    rw [happ]
    have hsucc : Fin.succAbove i0 j0 = i1 := by
      dsimp [i0, j0, i1]
    simp only [Prod.fst, Prod.snd]
    rw [hsucc]
  have hmp := measurePreserving_piFinSuccAbove μseq i0
  have hDzero : (Measure.pi μseq) {x : Fin 16 → ℝ | x i0 = x i1} = 0 := by
    rw [hDpre]
    change (Measure.pi μseq) (e ⁻¹' Dprod) = 0
    rw [← e.map_apply Dprod, hmp.map_eq]
    exact hDprod_zero
  have hsub : {x : Fin 16 → ℝ | sampleVariance35 16 x = 0} ⊆
      {x : Fin 16 → ℝ | x i0 = x i1} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hsum : (∑ i : Fin 16, (x i - sampleMean35 16 x) ^ 2) = 0 := by
      unfold sampleVariance35 at hx
      have hcoef : (1 / ((16 : ℝ) - 1)) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hx).resolve_left hcoef
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 16)),
        0 ≤ (x i - sampleMean35 16 x) ^ 2 := fun i _ => sq_nonneg _
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
    have h0 : (x i0 - sampleMean35 16 x) ^ 2 = 0 := hterms i0 (Finset.mem_univ _)
    have h1 : (x i1 - sampleMean35 16 x) ^ 2 = 0 := hterms i1 (Finset.mem_univ _)
    have hx0 : x i0 = sampleMean35 16 x := by
      have := sq_eq_zero_iff.mp h0
      linarith
    have hx1 : x i1 = sampleMean35 16 x := by
      have := sq_eq_zero_iff.mp h1
      linarith
    exact hx0.trans hx1.symm
  unfold normalSample35
  have hDreal : (Measure.pi μseq).real {x : Fin 16 → ℝ | x i0 = x i1} = 0 := by
    rw [Measure.real, hDzero]
    simp
  exact measureReal_mono_null hsub hDreal (measure_ne_top _ _)

private lemma sampleVariance35_16_nonneg (x : Fin 16 → ℝ) :
    0 ≤ sampleVariance35 16 x := by
  unfold sampleVariance35 sampleMean35
  have hsum : 0 ≤ ∑ i : Fin 16, (x i - (1 / (16 : ℝ)) * ∑ j : Fin 16, x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / ((16 : ℝ) - 1)) hsum

private lemma measurable_studentPivot35 (μ : ℝ) :
    Measurable (fun x : Fin 16 → ℝ => studentPivot35 16 μ x) := by
  unfold studentPivot35 sampleVariance35 sampleMean35
  fun_prop

private lemma mem_confidenceInterval_iff_pivot_Icc (μ q : ℝ) (x : Fin 16 → ℝ)
    (hvar : sampleVariance35 16 x ≠ 0) :
    μ ∈ confidenceInterval35 sampleSize35 (sampleMean35 16 x)
        (Real.sqrt (sampleVariance35 16 x)) q ↔
      studentPivot35 16 μ x ∈ Set.Icc (-q) q := by
  have hnonneg : 0 ≤ sampleVariance35 16 x := sampleVariance35_16_nonneg x
  have hpos : 0 < sampleVariance35 16 x := lt_of_le_of_ne hnonneg (Ne.symm hvar)
  have hsqrtpos : 0 < Real.sqrt (sampleVariance35 16 x) := Real.sqrt_pos.mpr hpos
  have hsqrtden : Real.sqrt (sampleVariance35 16 x / ((16 : ℕ) : ℝ)) =
      Real.sqrt (sampleVariance35 16 x) / 4 := by
    rw [Real.sqrt_div hnonneg ((16 : ℕ) : ℝ), sqrt_sixteen]
  have hdenpos : 0 < Real.sqrt (sampleVariance35 16 x) / 4 := by positivity
  have hcond : (μ ∈ confidenceInterval35 sampleSize35 (sampleMean35 16 x)
        (Real.sqrt (sampleVariance35 16 x)) q) ↔
      |sampleMean35 16 x - μ| ≤ q * (Real.sqrt (sampleVariance35 16 x) / 4) := by
    unfold confidenceInterval35
    simp only [sampleSize35, Set.mem_ofPred_eq, abs_sub_comm μ (sampleMean35 16 x)]
    have hsqrt16 : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by
      rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    rw [hsqrt16]
    constructor <;> intro h
    · convert h using 2 <;> ring
    · convert h using 2 <;> ring
  rw [hcond]
  have hpivot : studentPivot35 16 μ x =
      (sampleMean35 16 x - μ) / (Real.sqrt (sampleVariance35 16 x) / 4) := by
    unfold studentPivot35
    rw [hsqrtden]
  rw [hpivot]
  rw [Set.mem_Icc, ← abs_le]
  rw [abs_div, abs_of_pos hdenpos]
  rw [div_le_iff₀ hdenpos]

private lemma studentTPivot_hasLaw35 {μ σ2 : ℝ} (hσ2 : 0 < σ2) :
    (normalSample35 16 μ σ2).map (studentPivot35 16 μ) = studentTMeasure35 15 := by
  have hv : 0 < Real.toNNReal σ2 := Real.toNNReal_pos.mpr hσ2
  have hlaw := awesome_exams.ma212.sampling.meanPivot_hasLaw_t 15 (by norm_num) μ
    (Real.toNNReal σ2) hv
  have hfn : studentPivot35 16 μ = fun x : Fin 16 → ℝ =>
      (sampling.sampleMean 16 x - μ) /
        (Real.sqrt (sampling.sampleVar 16 x) / Real.sqrt ((15 : ℝ) + 1)) := by
    ext x
    have hmean : sampleMean35 16 x = sampling.sampleMean 16 x := by
      unfold sampleMean35 sampling.sampleMean; ring
    have hvar : sampleVariance35 16 x = sampling.sampleVar 16 x := by
      unfold sampleVariance35 sampling.sampleVar; rw [hmean]; ring
    unfold studentPivot35
    rw [hmean, hvar, Real.sqrt_div (by
      unfold sampling.sampleVar
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))]
    norm_num
  have htm : sampling.tMeasure (15 : ℝ) = studentTMeasure35 15 := by
    unfold sampling.tMeasure studentTMeasure35 sampling.tPDF studentTDensity35
    congr 1; ext x
    rw [ite_eq_left (by norm_num : (0 : ℝ) < 15)]
    congr 1; congr 1 <;> norm_num
  rw [normalSample35, hfn, ← htm]
  simpa only [Nat.cast_ofNat, show (15 : ℕ) + 1 = 16 by rfl] using hlaw

private lemma chiSquarePivot_hasLaw35 {μ σ2 : ℝ} (hσ2 : 0 < σ2) :
    (normalSample35 16 μ σ2).map (chiSquarePivot35 16 σ2) = chiSquareMeasure35 15 := by
  have hv : 0 < Real.toNNReal σ2 := Real.toNNReal_pos.mpr hσ2
  have hlaw := awesome_exams.ma212.sampling.varPivot_hasLaw_chiSq 15 (by norm_num) μ
    (Real.toNNReal σ2) hv
  have hfn : chiSquarePivot35 16 σ2 = fun x : Fin 16 → ℝ =>
      (15 : ℝ) * sampling.sampleVar 16 x / ((Real.toNNReal σ2 : NNReal) : ℝ) := by
    ext x
    have hmean : sampleMean35 16 x = sampling.sampleMean 16 x := by
      unfold sampleMean35 sampling.sampleMean; ring
    have hvar : sampleVariance35 16 x = sampling.sampleVar 16 x := by
      unfold sampleVariance35 sampling.sampleVar; rw [hmean]; ring
    unfold chiSquarePivot35
    rw [hvar, Real.coe_toNNReal σ2 hσ2.le]
    norm_num
  have hcm : gammaMeasure ((15 : ℝ) / 2) (1 / 2) = chiSquareMeasure35 15 := by
    ext s hs
    unfold gammaMeasure chiSquareMeasure35
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    refine setLIntegral_congr_fun_ae hs ?_
    filter_upwards [ae_iff.mpr (by
      have : {x : ℝ | ¬x ≠ 0} = {0} := by ext x; simp
      rw [this]; exact Real.volume_singleton)] with x hxne
    intro _
    change ENNReal.ofReal (gammaPDFReal ((15 : ℝ) / 2) (1 / 2) x) =
      ENNReal.ofReal (chiSquareDensity35 15 x)
    congr 1
    unfold gammaPDFReal chiSquareDensity35
    by_cases hx : 0 < x
    · rw [ite_eq_left hx.le, ite_eq_left hx]
      have hdiv : ((1 / 2 : ℝ) ^ ((15 : ℝ) / 2)) = (Real.rpow 2 ((15 : ℝ) / 2))⁻¹ := by
        change (1 / 2 : ℝ) ^ ((15 : ℝ) / 2) = (2 ^ ((15 : ℝ) / 2))⁻¹
        rw [one_div, Real.inv_rpow (by norm_num)]
      have hxr : x ^ (((15 : ℝ) / 2) - 1) = Real.rpow x ((15 : ℝ) / 2 - 1) := rfl
      rw [hdiv, hxr]
      push_cast
      ring_nf
    · have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp hx) hxne
      rw [ite_eq_right (not_le.mpr hlt), ite_eq_right hx]
  rw [normalSample35, hfn, ← hcm]
  simpa only [Nat.cast_ofNat, show (15 : ℕ) + 1 = 16 by rfl] using hlaw

private lemma coverage35 {μ σ2 q_t : ℝ} (hσ2 : 0 < σ2)
    (hq : IsQuantile (studentTMeasure35 15) (39 / 40) q_t) :
    (normalSample35 sampleSize35 μ σ2).real
      {x : Fin sampleSize35 → ℝ |
        μ ∈ confidenceInterval35 sampleSize35 (sampleMean35 sampleSize35 x)
          (Real.sqrt (sampleVariance35 sampleSize35 x)) q_t} = 19 / 20 := by
  change (normalSample35 16 μ σ2).real
    {x : Fin 16 → ℝ |
      μ ∈ confidenceInterval35 16 (sampleMean35 16 x)
        (Real.sqrt (sampleVariance35 16 x)) q_t} = 19 / 20
  let P : Measure (Fin 16 → ℝ) := normalSample35 16 μ σ2
  haveI hP : IsProbabilityMeasure (normalSample35 16 μ σ2) := by
    dsimp [normalSample35]
    infer_instance
  have hLaw' : (normalSample35 16 μ σ2).map (studentPivot35 16 μ) =
      studentTMeasure35 15 := studentTPivot_hasLaw35 hσ2
  have hprobT : IsProbabilityMeasure (studentTMeasure35 15) := by
    rw [← hLaw']
    infer_instance
  let E : Set (Fin 16 → ℝ) :=
    {x | μ ∈ confidenceInterval35 16 (sampleMean35 16 x)
      (Real.sqrt (sampleVariance35 16 x)) q_t}
  let N : Set (Fin 16 → ℝ) := {x | sampleVariance35 16 x = 0}
  let E' : Set (Fin 16 → ℝ) :=
    {x | studentPivot35 16 μ x ∈ Set.Icc (-q_t) q_t}
  have hN : P.real N = 0 := by
    dsimp [P, N]
    exact sampleVariance35_null_measure hσ2
  have hiff : ∀ x : Fin 16 → ℝ, x ∉ N → (x ∈ E ↔ x ∈ E') := by
    intro x hxN
    dsimp [E, E', N] at hxN ⊢
    exact mem_confidenceInterval_iff_pivot_Icc μ q_t x hxN
  have hzero_union_diff : P.real ((E ∪ N) \ E) = 0 := by
    have hsub : (E ∪ N) \ E ⊆ N := by
      intro x hx
      rcases hx with ⟨hEunion, hnotE⟩
      rcases hEunion with hE | hN'
      · exact absurd hE hnotE
      · exact hN'
    exact measureReal_mono_null hsub hN (measure_ne_top _ _)
  have hEeq : P.real E = P.real (E ∪ N) :=
    measureReal_eq_measureReal_of_null_sdiff Set.subset_union_left hzero_union_diff
      (measure_ne_top _ _)
  have hE'subset : E' ⊆ E ∪ N := by
    intro x hxE'
    by_cases hxN : x ∈ N
    · exact Or.inr hxN
    · exact Or.inl ((hiff x hxN).mpr hxE')
  have hzero_union_diff' : P.real ((E ∪ N) \ E') = 0 := by
    have hsub : (E ∪ N) \ E' ⊆ N := by
      intro x hx
      rcases hx with ⟨hEunion, hnotE'⟩
      by_cases hxN : x ∈ N
      · exact hxN
      · rcases hEunion with hE | hN'
        · exact absurd ((hiff x hxN).mp hE) hnotE'
        · exact hN'
    exact measureReal_mono_null hsub hN (measure_ne_top _ _)
  have hE'eq : P.real E' = P.real (E ∪ N) :=
    measureReal_eq_measureReal_of_null_sdiff hE'subset hzero_union_diff'
      (measure_ne_top _ _)
  have hEE' : P.real E = P.real E' := hEeq.trans hE'eq.symm
  have hE'measure : P.real E' = 19 / 20 := by
    have hmeas : Measurable (fun x : Fin 16 → ℝ => studentPivot35 16 μ x) :=
      measurable_studentPivot35 μ
    have hmap : P.real E' =
        (P.map (studentPivot35 16 μ)).real (Set.Icc (-q_t) q_t) := by
      rw [map_measureReal_apply hmeas measurableSet_Icc]
      rfl
    rw [hmap]
    have hLawP : P.map (studentPivot35 16 μ) = studentTMeasure35 15 := hLaw'
    rw [hLawP]
    exact (studentTMeasure35_Icc_quantile hprobT hq).2
  dsimp [E] at hEE'
  rw [hEE', hE'measure]

theorem p3_5_1 : p3_5_1_stmt := by
  refine ⟨sqrt_sampleVar35, confidenceInterval35_table_val, ?_⟩
  intro q_t hq
  refine ⟨confidenceInterval35_eq_Icc q_t, confidenceInterval35_endpoints_envelope, ?_⟩
  intro μ σ2 hσ2
  exact coverage35 hσ2 hq

private lemma measurable_chiSquarePivot35 (σ2 : ℝ) :
    Measurable (fun x : Fin 16 → ℝ => chiSquarePivot35 16 σ2 x) := by
  unfold chiSquarePivot35 sampleVariance35 sampleMean35
  fun_prop

private lemma observedChiSquare35_eq : observedChiSquare35 = 24 := by
  unfold observedChiSquare35 sampleSize35 sampleVar35
  norm_num

private lemma chiSquareStat35_eq (x : Fin 16 → ℝ) :
    chiSquareStat35 x = 150 * sampleVariance35 16 x := by
  unfold chiSquareStat35
  field_simp
  ring

private lemma chiSquareStat35_le_pivot16 {σ2 : ℝ} (hσ2 : 0 < σ2)
    (hH0 : H0Variance35 σ2) (x : Fin 16 → ℝ) :
    chiSquareStat35 x ≤ chiSquarePivot35 16 σ2 x := by
  rw [chiSquareStat35_eq x]
  unfold chiSquarePivot35
  have hs2 : 0 ≤ sampleVariance35 16 x := sampleVariance35_16_nonneg x
  have hH0' : σ2 ≤ 1 / 10 := hH0
  rw [le_div_iff₀ hσ2]
  norm_num
  nlinarith [hs2, hH0']

private lemma rejectVarianceUpper_prob_le {μ σ2 q_chi : ℝ} (hσ2 : 0 < σ2)
    (hH0 : H0Variance35 σ2)
    (hq : IsQuantile (chiSquareMeasure35 15) (19 / 20) q_chi) :
    (normalSample35 sampleSize35 μ σ2).real
      {x : Fin sampleSize35 → ℝ | rejectVarianceUpper35 q_chi x} ≤ 1 / 20 := by
  change (normalSample35 16 μ σ2).real
    {x : Fin 16 → ℝ | rejectVarianceUpper35 q_chi x} ≤ 1 / 20
  let P : Measure (Fin 16 → ℝ) := normalSample35 16 μ σ2
  haveI hP : IsProbabilityMeasure P := by
    dsimp [P, normalSample35]
    infer_instance
  have hLaw' : P.map (chiSquarePivot35 16 σ2) = chiSquareMeasure35 15 :=
    chiSquarePivot_hasLaw35 hσ2
  have hprobChi : IsProbabilityMeasure (chiSquareMeasure35 15) := by
    rw [← hLaw']
    infer_instance
  let R : Set (Fin 16 → ℝ) := {x | rejectVarianceUpper35 q_chi x}
  let S : Set (Fin 16 → ℝ) := {x | q_chi < chiSquarePivot35 16 σ2 x}
  have hsubset : R ⊆ S := by
    intro x hx
    dsimp [R, S] at hx ⊢
    unfold rejectVarianceUpper35 at hx
    have hle := chiSquareStat35_le_pivot16 hσ2 hH0 x
    linarith
  have hmono : P.real R ≤ P.real S :=
    measureReal_mono (μ := P) hsubset (measure_ne_top _ _)
  have hSmeasure : P.real S = 1 / 20 := by
    have hmeas : Measurable (fun x : Fin 16 → ℝ => chiSquarePivot35 16 σ2 x) :=
      measurable_chiSquarePivot35 σ2
    have hmap : P.real S =
        (P.map (chiSquarePivot35 16 σ2)).real (Set.Ioi q_chi) := by
      rw [map_measureReal_apply hmeas measurableSet_Ioi]
      rfl
    rw [hmap, hLaw']
    haveI := hprobChi
    have hcomp : Set.Ioi q_chi = (Set.Iic q_chi)ᶜ := by ext y; simp
    rw [hcomp, measureReal_compl measurableSet_Iic, probReal_univ, hq.1]
    norm_num
  exact hmono.trans (le_of_eq hSmeasure)

theorem p3_5_2 : p3_5_2_stmt := by
  refine ⟨observedChiSquare35_eq, ?_⟩
  intro q_chi hq hqapprox
  constructor
  · unfold rejectVarianceUpperFromVar35 sampleVar35
    have hval : ((16 : ℝ) - 1) * (16 / 100) / (1 / 10) = 24 := by norm_num
    rw [hval]
    have hge : (24 : ℝ) ≤ q_chi := by
      have := abs_le.mp hqapprox
      linarith [this.1]
    intro hlt
    linarith
  · intro μ σ2 hσ2 hH0
    exact rejectVarianceUpper_prob_le hσ2 hH0 hq

theorem p3_5 : p3_5_stmt := ⟨p3_5_1, p3_5_2⟩

end

end awesome_exams.ma212.final.y2020_spring.p3_5
