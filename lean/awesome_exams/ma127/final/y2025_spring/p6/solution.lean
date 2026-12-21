module

public import awesome_exams.ma127.final.y2025_spring.p6.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p6

open MeasureTheory Set

public section

private noncomputable def e1 : P3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2

private noncomputable def e2 : ℝ × (Fin 2 → ℝ) ≃ᵐ ℝ × ℂ :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) Complex.measurableEquivPi.symm

private noncomputable def p3Equiv : P3 ≃ᵐ ℝ × ℂ := e1.trans e2

private lemma p3Equiv_measurePreserving :
    MeasurePreserving p3Equiv (volume : Measure P3) (volume : Measure (ℝ × ℂ)) := by
  have h1 : MeasurePreserving e1 (volume : Measure P3)
      (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin 3 => (volume : Measure ℝ)) 2
  have hc : MeasurePreserving
      (Complex.measurableEquivPi.symm : (Fin 2 → ℝ) → ℂ)
      (volume : Measure (Fin 2 → ℝ)) (volume : Measure ℂ) :=
    MeasurePreserving.symm Complex.measurableEquivPi
      Complex.volume_preserving_equiv_pi
  have h2 : MeasurePreserving e2 (volume : Measure (ℝ × (Fin 2 → ℝ)))
      (volume : Measure (ℝ × ℂ)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod hc
  exact h2.comp h1

private lemma p3Equiv_apply (p : P3) :
    p3Equiv p = (p 2, (p 0 : ℂ) + (p 1 : ℂ) * Complex.I) := by
  change e2 (e1 p) = _
  simp only [e1, MeasurableEquiv.piFinSuccAbove_apply]
  change (((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivPi.symm)
      (p 2, Fin.removeNth 2 p)) = _
  change (((Equiv.refl ℝ).prodCongr Complex.measurableEquivPi.symm.toEquiv)
      (p 2, Fin.removeNth 2 p)) = _
  rw [Equiv.prodCongr_apply]
  simp only [Equiv.refl_apply, Prod.map_apply]
  change (p 2, Complex.measurableEquivPi.symm (Fin.removeNth 2 p)) = _
  simp [Complex.measurableEquivPi_symm_apply, Fin.removeNth_apply, Fin.succAbove]

private lemma p3Equiv_fst (p : P3) : (p3Equiv p).1 = p 2 := by
  rw [p3Equiv_apply]

private lemma p3Equiv_snd_re (p : P3) : (p3Equiv p).2.re = p 0 := by
  rw [p3Equiv_apply]
  simp

private lemma p3Equiv_snd_im (p : P3) : (p3Equiv p).2.im = p 1 := by
  rw [p3Equiv_apply]
  simp

private lemma p3Equiv_norm_sq (p : P3) :
    ‖(p3Equiv p).2‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, p3Equiv_snd_re, p3Equiv_snd_im]
  ring

private def regionC6 : Set (ℝ × ℂ) :=
  {q : ℝ × ℂ | ‖q.2‖ ^ 2 ≤ q.1 ∧ q.1 ≤ 1}

private lemma preimage_regionC6 : p3Equiv ⁻¹' regionC6 = region6 := by
  ext p
  simp only [Set.mem_preimage, regionC6, region6, Set.mem_ofPred_eq]
  rw [p3Equiv_fst, p3Equiv_norm_sq]

private lemma neg_mem_closedBall_iff (R : ℝ) (w : ℂ) :
    -w ∈ Metric.closedBall (0 : ℂ) R ↔ w ∈ Metric.closedBall (0 : ℂ) R := by
  rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_zero_right]
  simp [norm_neg]

private lemma integral_re_closedBall (R : ℝ) :
    ∫ w in Metric.closedBall (0 : ℂ) R, w.re = 0 := by
  let s : Set ℂ := Metric.closedBall (0 : ℂ) R
  let f : ℂ → ℝ := s.indicator Complex.re
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  have hset : ∫ w in s, w.re = ∫ w : ℂ, f w := (integral_indicator hs).symm
  have hneg : (fun w : ℂ => f (-w)) = fun w : ℂ => -f w := by
    funext w
    by_cases hw : w ∈ s
    · have hnegw : -w ∈ s := (neg_mem_closedBall_iff R w).mpr hw
      simp [f, s, hw, hnegw, Complex.neg_re]
    · have hnegw : -w ∉ s := fun h => hw ((neg_mem_closedBall_iff R w).mp h)
      simp [f, s, hw, hnegw]
  have hI := integral_neg_eq_self f (volume : Measure ℂ)
  rw [hneg, integral_neg] at hI
  have : (∫ w : ℂ, f w) = 0 := by linarith
  rw [hset]
  exact this

private lemma integral_im_closedBall (R : ℝ) :
    ∫ w in Metric.closedBall (0 : ℂ) R, w.im = 0 := by
  let s : Set ℂ := Metric.closedBall (0 : ℂ) R
  let f : ℂ → ℝ := s.indicator Complex.im
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  have hset : ∫ w in s, w.im = ∫ w : ℂ, f w := (integral_indicator hs).symm
  have hneg : (fun w : ℂ => f (-w)) = fun w : ℂ => -f w := by
    funext w
    by_cases hw : w ∈ s
    · have hnegw : -w ∈ s := (neg_mem_closedBall_iff R w).mpr hw
      simp [f, s, hw, hnegw, Complex.neg_im]
    · have hnegw : -w ∉ s := fun h => hw ((neg_mem_closedBall_iff R w).mp h)
      simp [f, s, hw, hnegw]
  have hI := integral_neg_eq_self f (volume : Measure ℂ)
  rw [hneg, integral_neg] at hI
  have : (∫ w : ℂ, f w) = 0 := by linarith
  rw [hset]
  exact this

private lemma real_volume_closedBall_complex (R : ℝ) (hR : 0 ≤ R) :
    (volume : Measure ℂ).real (Metric.closedBall (0 : ℂ) R) = R ^ 2 * Real.pi := by
  rw [Measure.real_def, Complex.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR]
  norm_num [NNReal.coe_real_pi]

private lemma regionC6_measurable : MeasurableSet regionC6 := by
  have hcont : Continuous fun q : ℝ × ℂ => ‖q.2‖ ^ 2 := by fun_prop
  exact (measurableSet_le hcont.measurable continuous_fst.measurable).inter
    (measurableSet_le continuous_fst.measurable continuous_const.measurable)

private lemma regionC6_subset_box :
    regionC6 ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1 := by
  intro q hq
  simp only [regionC6, Set.mem_ofPred_eq] at hq
  rcases hq with ⟨h1, h2⟩
  have hq1nonneg : 0 ≤ q.1 := le_trans (sq_nonneg ‖q.2‖) h1
  have hnormle : ‖q.2‖ ≤ 1 := by
    have h := Real.le_sqrt_of_sq_le (y := 1) (le_trans h1 h2)
    simpa using h
  refine ⟨⟨hq1nonneg, h2⟩, ?_⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hnormle

private lemma regionC6_volume_lt_top : volume regionC6 < ⊤ := by
  have hbox : volume (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) < ⊤ := by
    rw [Measure.volume_eq_prod ℝ ℂ, Measure.prod_prod, Real.volume_Icc, Complex.volume_closedBall]
    simp
  exact lt_of_le_of_lt (measure_mono regionC6_subset_box) hbox

private lemma slice_regionC6 {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (w : ℂ) :
    (z, w) ∈ regionC6 ↔ w ∈ Metric.closedBall (0 : ℂ) (Real.sqrt z) := by
  simp only [regionC6, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro h
    exact Real.le_sqrt_of_sq_le h.1
  · intro h
    have hz0 : 0 ≤ z := hz.1
    have hsq : ‖w‖ ^ 2 ≤ z := by
      have h1 := pow_le_pow_left₀ (norm_nonneg w) h 2
      rw [Real.sq_sqrt hz0] at h1
      exact h1
    exact ⟨hsq, hz.2⟩

private lemma not_mem_regionC6_of_notMem_Icc {z : ℝ} (hz : z ∉ Set.Icc (0 : ℝ) 1) :
    ∀ w : ℂ, (z, w) ∉ regionC6 := by
  intro w h
  simp only [regionC6, Set.mem_ofPred_eq] at h
  by_cases hneg : z < 0
  · have hsq : ‖w‖ ^ 2 ≤ z := h.1
    have hnn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    linarith
  · have hz0 : 0 ≤ z := le_of_not_gt hneg
    have hz1 : ¬ z ≤ 1 := fun hle => hz ⟨hz0, hle⟩
    linarith [h.2]

private lemma integral_regionC6_eq_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × ℂ → E) (hg : IntegrableOn g regionC6 (volume : Measure (ℝ × ℂ))) :
    (∫ q in regionC6, g q) =
      ∫ z in Set.Icc (0 : ℝ) 1,
        ∫ w in Metric.closedBall (0 : ℂ) (Real.sqrt z), g (z, w) := by
  let F : ℝ × ℂ → E := regionC6.indicator g
  have hIntF : Integrable F (volume : Measure (ℝ × ℂ)) :=
    (integrable_indicator_iff regionC6_measurable).mpr hg
  let I : ℝ → E := fun z => ∫ w : ℂ, F (z, w)
  have hFubini : (∫ q : ℝ × ℂ, F q) = ∫ z : ℝ, I z := by
    have h := integral_prod (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℂ)) F hIntF
    exact h
  have h_out_zero : ∀ z ∉ Set.Icc (0 : ℝ) 1, I z = 0 := by
    intro z hz
    have hfun : (fun w : ℂ => F (z, w)) = fun _ => 0 := by
      funext w
      have hmem : (z, w) ∉ regionC6 := not_mem_regionC6_of_notMem_Icc hz w
      simp [F, Set.indicator_of_notMem hmem]
    rw [show I z = ∫ w : ℂ, F (z, w) from rfl, hfun, integral_zero]
  have h_inner_Icc : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      I z = ∫ w in Metric.closedBall (0 : ℂ) (Real.sqrt z), g (z, w) := by
    intro z hz
    have hballmeas : MeasurableSet (Metric.closedBall (0 : ℂ) (Real.sqrt z)) :=
      Metric.isClosed_closedBall.measurableSet
    have hfun : (fun w : ℂ => F (z, w)) =
        (Metric.closedBall (0 : ℂ) (Real.sqrt z)).indicator (fun w => g (z, w)) := by
      funext w
      by_cases hw : w ∈ Metric.closedBall (0 : ℂ) (Real.sqrt z)
      · have hmem : (z, w) ∈ regionC6 := (slice_regionC6 hz w).mpr hw
        simp [F, Set.indicator_of_mem hmem, Set.indicator_of_mem hw]
      · have hmem : (z, w) ∉ regionC6 := fun h => hw ((slice_regionC6 hz w).mp h)
        simp [F, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hw]
    change (∫ w : ℂ, F (z, w)) = _
    rw [hfun, integral_indicator hballmeas]
  have houter : (∫ q : ℝ × ℂ, F q) = ∫ z in Set.Icc (0 : ℝ) 1, I z := by
    rw [hFubini]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Icc (0 : ℝ) 1) (f := I) h_out_zero).symm
  have hsetF : (∫ q in regionC6, g q) = ∫ q : ℝ × ℂ, F q :=
    (integral_indicator regionC6_measurable).symm
  rw [hsetF, houter]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  exact h_inner_Icc z hz

private lemma integrableOn_regionC6_const :
    IntegrableOn (fun _ : ℝ × ℂ => (1 : ℝ)) regionC6 (volume : Measure (ℝ × ℂ)) := by
  refine IntegrableOn.of_bound regionC6_volume_lt_top
    (continuous_const.continuousOn.aestronglyMeasurable regionC6_measurable) 1 ?_
  filter_upwards [ae_restrict_mem regionC6_measurable] with q _
  simp

private lemma integrableOn_regionC6_fst :
    IntegrableOn (fun q : ℝ × ℂ => q.1) regionC6 (volume : Measure (ℝ × ℂ)) := by
  refine IntegrableOn.of_bound regionC6_volume_lt_top
    (continuous_fst.continuousOn.aestronglyMeasurable regionC6_measurable) 1 ?_
  filter_upwards [ae_restrict_mem regionC6_measurable] with q hq
  simp only [regionC6, Set.mem_ofPred_eq] at hq
  have hq0 : 0 ≤ q.1 := le_trans (sq_nonneg ‖q.2‖) hq.1
  rw [Real.norm_eq_abs, abs_of_nonneg hq0]
  exact hq.2

private lemma integrableOn_regionC6_re :
    IntegrableOn (fun q : ℝ × ℂ => q.2.re) regionC6 (volume : Measure (ℝ × ℂ)) := by
  refine IntegrableOn.of_bound regionC6_volume_lt_top
    ((Complex.continuous_re.comp continuous_snd).continuousOn.aestronglyMeasurable
      regionC6_measurable) 1 ?_
  filter_upwards [ae_restrict_mem regionC6_measurable] with q hq
  simp only [regionC6, Set.mem_ofPred_eq] at hq
  have hnorm : ‖q.2‖ ≤ 1 := by
    have h := Real.le_sqrt_of_sq_le (y := 1) (le_trans hq.1 hq.2)
    simpa using h
  have hre : |q.2.re| ≤ ‖q.2‖ := Complex.abs_re_le_norm q.2
  rw [Real.norm_eq_abs]
  linarith

private lemma integrableOn_regionC6_im :
    IntegrableOn (fun q : ℝ × ℂ => q.2.im) regionC6 (volume : Measure (ℝ × ℂ)) := by
  refine IntegrableOn.of_bound regionC6_volume_lt_top
    ((Complex.continuous_im.comp continuous_snd).continuousOn.aestronglyMeasurable
      regionC6_measurable) 1 ?_
  filter_upwards [ae_restrict_mem regionC6_measurable] with q hq
  simp only [regionC6, Set.mem_ofPred_eq] at hq
  have hnorm : ‖q.2‖ ≤ 1 := by
    have h := Real.le_sqrt_of_sq_le (y := 1) (le_trans hq.1 hq.2)
    simpa using h
  have him : |q.2.im| ≤ ‖q.2‖ := Complex.abs_im_le_norm q.2
  rw [Real.norm_eq_abs]
  linarith

private lemma mass_inner {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∫ _ in Metric.closedBall (0 : ℂ) (Real.sqrt z), (1 : ℝ)) = Real.pi * z := by
  rw [setIntegral_const, smul_eq_mul, mul_one,
    real_volume_closedBall_complex (Real.sqrt z) (Real.sqrt_nonneg z),
    Real.sq_sqrt hz.1]
  ring

private lemma moment2_inner {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∫ _ in Metric.closedBall (0 : ℂ) (Real.sqrt z), z) = Real.pi * z ^ 2 := by
  rw [setIntegral_const, smul_eq_mul,
    real_volume_closedBall_complex (Real.sqrt z) (Real.sqrt_nonneg z),
    Real.sq_sqrt hz.1]
  ring

private lemma mass_regionC6 : (∫ _ in regionC6, (1 : ℝ)) = Real.pi / 2 := by
  rw [integral_regionC6_eq_iter (fun _ : ℝ × ℂ => (1 : ℝ)) integrableOn_regionC6_const]
  have hcongr : (∫ z in Set.Icc (0 : ℝ) 1,
      ∫ w in Metric.closedBall (0 : ℂ) (Real.sqrt z), (1 : ℝ)) =
      ∫ z in Set.Icc (0 : ℝ) 1, Real.pi * z :=
    setIntegral_congr_fun measurableSet_Icc (fun z hz => mass_inner hz)
  rw [hcongr]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

private lemma moment2_regionC6 : (∫ q in regionC6, q.1) = Real.pi / 3 := by
  rw [integral_regionC6_eq_iter (fun q : ℝ × ℂ => q.1) integrableOn_regionC6_fst]
  have hcongr : (∫ z in Set.Icc (0 : ℝ) 1,
      ∫ w in Metric.closedBall (0 : ℂ) (Real.sqrt z), (z, w).1) =
      ∫ z in Set.Icc (0 : ℝ) 1, Real.pi * z ^ 2 :=
    setIntegral_congr_fun measurableSet_Icc (fun z hz => moment2_inner hz)
  rw [hcongr]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

private lemma moment0_regionC6 : (∫ q in regionC6, q.2.re) = 0 := by
  rw [integral_regionC6_eq_iter (fun q : ℝ × ℂ => q.2.re) integrableOn_regionC6_re]
  have hfun : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (∫ w in Metric.closedBall (0 : ℂ) (Real.sqrt z), (z, w).2.re) = 0 := by
    intro z _
    simpa using integral_re_closedBall (R := Real.sqrt z)
  rw [setIntegral_congr_fun measurableSet_Icc hfun]
  simp

private lemma moment1_regionC6 : (∫ q in regionC6, q.2.im) = 0 := by
  rw [integral_regionC6_eq_iter (fun q : ℝ × ℂ => q.2.im) integrableOn_regionC6_im]
  have hfun : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (∫ w in Metric.closedBall (0 : ℂ) (Real.sqrt z), (z, w).2.im) = 0 := by
    intro z _
    simpa using integral_im_closedBall (R := Real.sqrt z)
  rw [setIntegral_congr_fun measurableSet_Icc hfun]
  simp

private lemma mass6_eq : mass6 = Real.pi / 2 := by
  unfold mass6
  have h := p3Equiv_measurePreserving.setIntegral_preimage_emb
    p3Equiv.measurableEmbedding (fun _ : ℝ × ℂ => (1 : ℝ)) regionC6
  rw [preimage_regionC6] at h
  exact h.trans mass_regionC6

private lemma moment6_eq (i : Fin 3) :
    moment6 i = (∫ q in regionC6, ![q.2.re, q.2.im, q.1] i) := by
  unfold moment6
  have hregion6_meas : MeasurableSet region6 := by
    rw [← preimage_regionC6]
    exact regionC6_measurable.preimage p3Equiv.measurable
  have h := p3Equiv_measurePreserving.setIntegral_preimage_emb
    p3Equiv.measurableEmbedding (fun q : ℝ × ℂ => ![q.2.re, q.2.im, q.1] i) regionC6
  rw [preimage_regionC6] at h
  have hleft : (∫ p in region6,
      ![((p3Equiv p).2).re, ((p3Equiv p).2).im, (p3Equiv p).1] i) =
      ∫ p in region6, p i := by
    apply setIntegral_congr_fun hregion6_meas
    intro p _
    fin_cases i
    · simp [p3Equiv_snd_re]
    · simp [p3Equiv_snd_im]
    · simp [p3Equiv_fst]
  exact hleft.symm.trans h

private lemma moment6_zero : moment6 0 = 0 := by
  rw [moment6_eq 0]
  have hfun : (fun q : ℝ × ℂ => ![q.2.re, q.2.im, q.1] (0 : Fin 3)) =
      fun q : ℝ × ℂ => q.2.re := by
    funext q; simp
  rw [hfun]
  exact moment0_regionC6

private lemma moment6_one : moment6 1 = 0 := by
  rw [moment6_eq 1]
  have hfun : (fun q : ℝ × ℂ => ![q.2.re, q.2.im, q.1] (1 : Fin 3)) =
      fun q : ℝ × ℂ => q.2.im := by
    funext q; simp
  rw [hfun]
  exact moment1_regionC6

private lemma moment6_two : moment6 2 = Real.pi / 3 := by
  rw [moment6_eq 2]
  have hfun : (fun q : ℝ × ℂ => ![q.2.re, q.2.im, q.1] (2 : Fin 3)) =
      fun q : ℝ × ℂ => q.1 := by
    funext q; simp
  rw [hfun]
  exact moment2_regionC6

theorem p6 : p6_stmt := by
  unfold p6_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mass6_eq]
    positivity
  · unfold centroid6
    rw [moment6_zero]
    simp
  · unfold centroid6
    rw [moment6_one]
    simp
  · unfold centroid6
    rw [moment6_two, mass6_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]

end

end awesome_exams.ma127.final.y2025_spring.p6
