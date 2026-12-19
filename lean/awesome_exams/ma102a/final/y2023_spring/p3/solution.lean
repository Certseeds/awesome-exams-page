module

public import awesome_exams.ma102a.final.y2023_spring.p3.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2023_spring.p3

open MeasureTheory Set
open scoped Interval

public section

/-! # 第 3 题解答

用 Fubini 定理和柱坐标切片（固定 $z$ 后对平面圆盘积分）直接计算
`region3 a` 上的集合积分。
-/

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

private lemma p3Equiv_norm_eq_sqrt (p : P3) :
    ‖(p3Equiv p).2‖ = Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, p3Equiv_snd_re, p3Equiv_snd_im]

private lemma p3Equiv_image_region3 (a : ℝ) :
    p3Equiv '' region3 a =
      {q : ℝ × ℂ | q.1 ^ 2 + ‖q.2‖ ^ 2 ≤ a ^ 2 ∧ ‖q.2‖ ≤ q.1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hnorm := p3Equiv_norm_eq_sqrt p
    have hfst := p3Equiv_fst p
    have hsqrt_sq : (Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) ^ 2 =
        (p 0) ^ 2 + (p 1) ^ 2 := Real.sq_sqrt (by positivity)
    simp only [Set.mem_ofPred_eq] at hp ⊢
    rw [hfst, hnorm]
    constructor
    · nlinarith [hp.1]
    · exact hp.2
  · intro hq
    refine ⟨p3Equiv.symm q, ?_, p3Equiv.apply_symm_apply q⟩
    set p : P3 := p3Equiv.symm q with hpdef
    have hep : p3Equiv p = q := p3Equiv.apply_symm_apply q
    have hnorm := p3Equiv_norm_eq_sqrt p
    have hfst := p3Equiv_fst p
    have hsqrt_sq : (Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) ^ 2 =
        (p 0) ^ 2 + (p 1) ^ 2 := Real.sq_sqrt (by positivity)
    rw [← hep] at hq
    simp only [Set.mem_ofPred_eq] at hq ⊢
    rw [hfst, hnorm] at hq
    constructor
    · have h := hq.1
      nlinarith
    · exact hq.2

private noncomputable def regionC (a : ℝ) : Set (ℝ × ℂ) :=
  {q | q.1 ^ 2 + ‖q.2‖ ^ 2 ≤ a ^ 2 ∧ ‖q.2‖ ≤ q.1}

private lemma regionC_measurable (a : ℝ) : MeasurableSet (regionC a) := by
  have h1 : IsClosed {q : ℝ × ℂ | q.1 ^ 2 + ‖q.2‖ ^ 2 ≤ a ^ 2} :=
    isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {q : ℝ × ℂ | ‖q.2‖ ≤ q.1} :=
    isClosed_le (by fun_prop) continuous_fst
  exact (h1.inter h2).measurableSet

private lemma regionC_subset_box {a : ℝ} (ha : 0 < a) :
    regionC a ⊆ Set.Icc (0 : ℝ) a ×ˢ Metric.closedBall (0 : ℂ) a := by
  intro q hq
  simp only [regionC, Set.mem_ofPred_eq] at hq
  have hq1_nonneg : 0 ≤ q.1 := le_trans (norm_nonneg q.2) hq.2
  have hq1_sq : q.1 ^ 2 ≤ a ^ 2 := by nlinarith [hq.1, sq_nonneg ‖q.2‖]
  have hq1_le : q.1 ≤ a := by
    have hle : |q.1| ≤ |a| := (sq_le_sq).mp hq1_sq
    rwa [abs_of_nonneg hq1_nonneg, abs_of_pos ha] at hle
  have hq2_sq : ‖q.2‖ ^ 2 ≤ a ^ 2 := by nlinarith [hq.1, sq_nonneg q.1]
  have hq2_le : ‖q.2‖ ≤ a := by
    have hle : |‖q.2‖| ≤ |a| := (sq_le_sq).mp hq2_sq
    rwa [abs_of_nonneg (norm_nonneg q.2), abs_of_pos ha] at hle
  refine ⟨⟨hq1_nonneg, hq1_le⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hq2_le

private lemma regionC_volume_lt_top {a : ℝ} (ha : 0 < a) :
    volume (regionC a) < ⊤ := by
  have hbox : volume (Set.Icc (0 : ℝ) a ×ˢ Metric.closedBall (0 : ℂ) a) < ⊤ := by
    have hvol : (volume : Measure (ℝ × ℂ)) =
        (volume : Measure ℝ).prod (volume : Measure ℂ) := Measure.volume_eq_prod ℝ ℂ
    rw [hvol, Measure.prod_prod, Real.volume_Icc, Complex.volume_closedBall]
    simp [ENNReal.mul_lt_top_iff]
  exact lt_of_le_of_lt (measure_mono (regionC_subset_box ha)) hbox

private lemma integrableOn_regionC_fst {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun q : ℝ × ℂ => q.1) (regionC a) volume := by
  refine MeasureTheory.IntegrableOn.of_bound (regionC_volume_lt_top ha)
    (continuous_fst.continuousOn.aestronglyMeasurable (regionC_measurable a)) a ?_
  filter_upwards [ae_restrict_mem (regionC_measurable a)] with q hq
  simp only [regionC, Set.mem_ofPred_eq] at hq
  have hq1_nonneg : 0 ≤ q.1 := le_trans (norm_nonneg q.2) hq.2
  have hq1_sq : q.1 ^ 2 ≤ a ^ 2 := by nlinarith [hq.1, sq_nonneg ‖q.2‖]
  have hq1_le : q.1 ≤ a := by
    have hle : |q.1| ≤ |a| := (sq_le_sq).mp hq1_sq
    rwa [abs_of_nonneg hq1_nonneg, abs_of_pos ha] at hle
  rw [Real.norm_eq_abs, abs_of_nonneg hq1_nonneg]
  exact hq1_le

private lemma real_volume_closedBall_complex (R : ℝ) (hR : 0 ≤ R) :
    (volume : Measure ℂ).real (Metric.closedBall (0 : ℂ) R) = R ^ 2 * Real.pi := by
  rw [Measure.real_def, Complex.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR]
  norm_num [NNReal.coe_real_pi]

private lemma slice_regionC {a : ℝ} {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) a) :
    ∀ w : ℂ,
      ((z, w) ∈ regionC a ↔
        w ∈ Metric.closedBall (0 : ℂ) (min z (Real.sqrt (a ^ 2 - z ^ 2)))) := by
  intro w
  have hz0 : 0 ≤ z := hz.1
  have hza : z ≤ a := hz.2
  have hbase : 0 ≤ a ^ 2 - z ^ 2 := by
    have : z ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hz0 hza 2
    linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (a ^ 2 - z ^ 2) := Real.sqrt_nonneg _
  rw [regionC, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro h
    have hcone : ‖w‖ ≤ z := h.2
    have hsphere : ‖w‖ ≤ Real.sqrt (a ^ 2 - z ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [h.1]
    exact le_min hcone hsphere
  · intro h
    have hwz : ‖w‖ ≤ z := le_trans h (min_le_left _ _)
    have hws : ‖w‖ ≤ Real.sqrt (a ^ 2 - z ^ 2) := le_trans h (min_le_right _ _)
    constructor
    · have hsq : ‖w‖ ^ 2 ≤ Real.sqrt (a ^ 2 - z ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg w) hws 2
      rw [Real.sq_sqrt hbase] at hsq
      nlinarith
    · exact hwz

private lemma not_mem_regionC_of_notMem_Icc {a : ℝ} (ha : 0 < a) {z : ℝ}
    (hz : z ∉ Set.Icc (0 : ℝ) a) : ∀ w : ℂ, (z, w) ∉ regionC a := by
  intro w h
  simp only [regionC, Set.mem_ofPred_eq] at h
  by_cases hneg : z < 0
  · have hle : ‖w‖ ≤ z := h.2
    have hnn : 0 ≤ ‖w‖ := norm_nonneg w
    linarith
  · have hz0 : 0 ≤ z := le_of_not_gt hneg
    have hza : ¬ z ≤ a := fun hle => hz ⟨hz0, hle⟩
    have hgt : a < z := lt_of_not_ge hza
    have hsq : a ^ 2 < z ^ 2 := by nlinarith
    have hnn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    nlinarith [h.1]

private lemma inner_integral_Icc {a : ℝ} {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) a) :
    (∫ w : ℂ, (regionC a).indicator (fun q : ℝ × ℂ => q.1) (z, w)) =
      z * (volume : Measure ℂ).real
        (Metric.closedBall (0 : ℂ) (min z (Real.sqrt (a ^ 2 - z ^ 2)))) := by
  let R : ℝ := min z (Real.sqrt (a ^ 2 - z ^ 2))
  have hballmeas : MeasurableSet (Metric.closedBall (0 : ℂ) R) :=
    Metric.isClosed_closedBall.measurableSet
  have hfun : (fun w : ℂ =>
      (regionC a).indicator (fun q : ℝ × ℂ => q.1) (z, w)) =
      (Metric.closedBall (0 : ℂ) R).indicator (fun _ => z) := by
    funext w
    by_cases hw : w ∈ Metric.closedBall (0 : ℂ) R
    · have hmem : (z, w) ∈ regionC a := (slice_regionC hz w).mpr hw
      simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hw]
    · have hmem : (z, w) ∉ regionC a := fun h => hw ((slice_regionC hz w).mp h)
      simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hw]
  rw [hfun, integral_indicator hballmeas, setIntegral_const, smul_eq_mul, mul_comm]

private lemma inner_integral_out {a : ℝ} (ha : 0 < a) {z : ℝ}
    (hz : z ∉ Set.Icc (0 : ℝ) a) :
    (∫ w : ℂ, (regionC a).indicator (fun q : ℝ × ℂ => q.1) (z, w)) = 0 := by
  have hfun : (fun w : ℂ =>
      (regionC a).indicator (fun q : ℝ × ℂ => q.1) (z, w)) = fun _ => 0 := by
    funext w
    have hmem : (z, w) ∉ regionC a := not_mem_regionC_of_notMem_Icc ha hz w
    simp [Set.indicator_of_notMem hmem]
  rw [hfun, integral_zero]

private lemma integral_regionC (a : ℝ) (ha : 0 < a) :
    (∫ q in regionC a, q.1) = Real.pi * a ^ 4 / 8 := by
  let F : ℝ × ℂ → ℝ := (regionC a).indicator (fun q : ℝ × ℂ => q.1)
  have hIntF : Integrable F (volume : Measure (ℝ × ℂ)) := by
    change Integrable ((regionC a).indicator (fun q : ℝ × ℂ => q.1))
      (volume : Measure (ℝ × ℂ))
    exact (integrable_indicator_iff (regionC_measurable a)).mpr
      (integrableOn_regionC_fst ha)
  let I : ℝ → ℝ := fun z => ∫ w : ℂ, F (z, w)
  have hIint : Integrable I volume := by
    have h := hIntF.integral_prod_left (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℂ))
    exact h
  have hFubini : (∫ q : ℝ × ℂ, F q) = ∫ z : ℝ, I z := by
    have h := integral_prod (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℂ)) F hIntF
    exact h
  have h_out_zero : ∀ z ∉ Set.Icc (0 : ℝ) a, I z = 0 := by
    intro z hz
    exact inner_integral_out ha hz
  have h_inner_Icc : ∀ z ∈ Set.Icc (0 : ℝ) a,
      I z = z * (volume : Measure ℂ).real
        (Metric.closedBall (0 : ℂ) (min z (Real.sqrt (a ^ 2 - z ^ 2)))) := by
    intro z hz
    exact inner_integral_Icc hz
  have houter : (∫ q : ℝ × ℂ, F q) = ∫ z in Set.Icc (0 : ℝ) a, I z := by
    rw [hFubini]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Icc (0 : ℝ) a) (f := I) h_out_zero).symm
  let c : ℝ := a / Real.sqrt 2
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc_pos : 0 < c := div_pos ha hsqrt2pos
  have hc_nonneg : 0 ≤ c := le_of_lt hc_pos
  have hc_le_a : c ≤ a := by
    unfold c
    rw [div_le_iff₀ hsqrt2pos]
    have hge1 : 1 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    nlinarith
  have hc_sq : c ^ 2 = a ^ 2 / 2 := by
    unfold c
    field_simp [hsqrt2pos.ne']
    rw [hsq2]
  have hc4 : c ^ 4 = a ^ 4 / 4 := by
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = (a ^ 2 / 2) ^ 2 := by rw [hc_sq]
      _ = a ^ 4 / 4 := by ring
  have h_union : Set.Icc (0 : ℝ) a = Set.Icc 0 c ∪ Set.Ioc c a := by
    ext z
    constructor
    · intro hz
      by_cases hzc : z ≤ c
      · exact Or.inl ⟨hz.1, hzc⟩
      · exact Or.inr ⟨lt_of_not_ge hzc, hz.2⟩
    · rintro (hz | hz)
      · exact ⟨hz.1, hz.2.trans hc_le_a⟩
      · exact ⟨le_trans hc_nonneg (le_of_lt hz.1), hz.2⟩
  have hdisj : Disjoint (Set.Icc (0 : ℝ) c) (Set.Ioc c a) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact not_lt_of_ge hz1.2 hz2.1
  have hsub1 : Set.Icc (0 : ℝ) c ⊆ Set.Icc (0 : ℝ) a :=
    fun z hz => ⟨hz.1, hz.2.trans hc_le_a⟩
  have hsub2 : Set.Ioc c a ⊆ Set.Icc (0 : ℝ) a :=
    fun z hz => ⟨le_trans hc_nonneg (le_of_lt hz.1), hz.2⟩
  have hI1 : IntegrableOn I (Set.Icc (0 : ℝ) c) volume :=
    hIint.integrableOn.mono_set hsub1
  have hI2 : IntegrableOn I (Set.Ioc c a) volume :=
    hIint.integrableOn.mono_set hsub2
  have hsplit : (∫ z in Set.Icc (0 : ℝ) a, I z) =
      (∫ z in Set.Icc (0 : ℝ) c, I z) + ∫ z in Set.Ioc c a, I z := by
    rw [h_union]
    exact setIntegral_union hdisj measurableSet_Ioc hI1 hI2
  have hfirst : (∫ z in Set.Icc (0 : ℝ) c, I z) = Real.pi * a ^ 4 / 16 := by
    have hcongr : ∀ z ∈ Set.Icc (0 : ℝ) c, I z = Real.pi * z ^ 3 := by
      intro z hz
      have hza : z ∈ Set.Icc (0 : ℝ) a := ⟨hz.1, hz.2.trans hc_le_a⟩
      have hinner := h_inner_Icc z hza
      have hmin : min z (Real.sqrt (a ^ 2 - z ^ 2)) = z := by
        apply min_eq_left
        have hz_sq_le_a : z ^ 2 ≤ a ^ 2 := by
          exact pow_le_pow_left₀ hz.1 (hz.2.trans hc_le_a) 2
        have hbase : 0 ≤ a ^ 2 - z ^ 2 := by linarith
        rw [Real.le_sqrt hz.1 hbase]
        have hz_sq : z ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hz.1 hz.2 2
        nlinarith [hc_sq]
      have hvol := real_volume_closedBall_complex z hz.1
      rw [hinner, hmin, hvol]
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hcongr]
    rw [integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le hc_nonneg]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    rw [hc4]
    norm_num
    ring
  have hsecond : (∫ z in Set.Ioc c a, I z) = Real.pi * a ^ 4 / 16 := by
    have hcongr : ∀ z ∈ Set.Ioc c a, I z =
        Real.pi * (a ^ 2 * z - z ^ 3) := by
      intro z hz
      have hz0 : 0 ≤ z := le_trans hc_nonneg (le_of_lt hz.1)
      have hza : z ∈ Set.Icc (0 : ℝ) a := ⟨hz0, hz.2⟩
      have hinner := h_inner_Icc z hza
      have hbase : 0 ≤ a ^ 2 - z ^ 2 := by
        have : z ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hz0 hz.2 2
        linarith
      have hmin : min z (Real.sqrt (a ^ 2 - z ^ 2)) =
          Real.sqrt (a ^ 2 - z ^ 2) := by
        apply min_eq_right
        rw [Real.sqrt_le_iff]
        refine ⟨hz0, ?_⟩
        have hz_sq : c ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hc_nonneg (le_of_lt hz.1) 2
        nlinarith [hc_sq]
      have hvol := real_volume_closedBall_complex
        (Real.sqrt (a ^ 2 - z ^ 2)) (Real.sqrt_nonneg _)
      rw [hinner, hmin, hvol, Real.sq_sqrt hbase]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    rw [← intervalIntegral.integral_of_le hc_le_a]
    have hfun : (fun z : ℝ => Real.pi * (a ^ 2 * z - z ^ 3)) =
        fun z : ℝ => (Real.pi * a ^ 2) * z - Real.pi * z ^ 3 := by
      funext z
      ring
    rw [hfun]
    rw [intervalIntegral.integral_sub]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [integral_id, integral_pow]
      rw [hc_sq, hc4]
      norm_num
      ring
    · apply Continuous.intervalIntegrable
      fun_prop
    · apply Continuous.intervalIntegrable
      fun_prop
  have hsetF : (∫ q in regionC a, q.1) = ∫ q : ℝ × ℂ, F q := by
    change (∫ q in regionC a, q.1) =
      ∫ q : ℝ × ℂ, (regionC a).indicator (fun q : ℝ × ℂ => q.1) q
    exact (integral_indicator (regionC_measurable a)).symm
  rw [hsetF, houter, hsplit, hfirst, hsecond]
  ring

theorem p3 : p3_stmt := by
  intro a ha
  unfold tripleIntegral3
  have hm := p3Equiv_measurePreserving.setIntegral_image_emb
    p3Equiv.measurableEmbedding (fun q : ℝ × ℂ => q.1) (region3 a)
  rw [p3Equiv_image_region3 a] at hm
  simp_rw [p3Equiv_fst] at hm
  exact hm.symm.trans (integral_regionC a ha)

end

end awesome_exams.ma102a.final.y2023_spring.p3
