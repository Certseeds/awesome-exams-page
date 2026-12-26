module

public import awesome_exams.ma212.midterm.y2021_spring.p3_6.statement
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false
set_option linter.style.openClassical false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_6

open MeasureTheory ProbabilityTheory
open Classical

@[expose] public section

private noncomputable def fXraw (k : ℝ) (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then k * Real.exp (-x) else 0

private noncomputable def fYraw (y : ℝ) : ℝ :=
  if 0 < y then Real.exp (-y) else 0

private noncomputable def μX (k : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (fXraw k x))

private noncomputable def μY : Measure ℝ :=
  volume.withDensity (fun y : ℝ => ENNReal.ofReal (fYraw y))

private lemma fXraw_nonneg (k : ℝ) (hk : 0 ≤ k) (x : ℝ) : 0 ≤ fXraw k x := by
  unfold fXraw
  split_ifs with h
  · exact mul_nonneg hk (Real.exp_pos (-x)).le
  · rfl

private lemma fYraw_nonneg (y : ℝ) : 0 ≤ fYraw y := by
  unfold fYraw
  split_ifs with h
  · exact (Real.exp_pos (-y)).le
  · rfl

private lemma fXraw_measurable (k : ℝ) : Measurable (fun x : ℝ => fXraw k x) := by
  have hset : MeasurableSet {x : ℝ | 0 < x ∧ x < 1} := by measurability
  unfold fXraw
  exact Measurable.ite hset
    (measurable_const.mul
      ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-x))).measurable))
    measurable_const

private lemma fYraw_measurable : Measurable (fun y : ℝ => fYraw y) := by
  have hset : MeasurableSet {y : ℝ | 0 < y} := measurableSet_Ioi
  unfold fYraw
  exact Measurable.ite hset
    ((by fun_prop : Continuous (fun y : ℝ => Real.exp (-y))).measurable)
    measurable_const

private lemma volume_withDensity_ofReal_real_apply {f : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hm : Measurable f) {S : Set ℝ} (hS : MeasurableSet S) :
    (volume.withDensity (fun x : ℝ => ENNReal.ofReal (f x))).real S = ∫ x in S, f x := by
  rw [withDensity_real_apply _ hS]
  have hfm : AEStronglyMeasurable f (volume.restrict S) :=
    hm.aestronglyMeasurable.restrict
  have hnn : 0 ≤ᵐ[volume.restrict S] f := ae_of_all _ hf
  exact (integral_eq_lintegral_of_nonneg_ae hnn hfm).symm

private lemma jointPDF36_factor (k x y : ℝ) :
    ENNReal.ofReal (jointPDF36 k x y) =
      ENNReal.ofReal (fXraw k x) * ENNReal.ofReal (fYraw y) := by
  unfold jointPDF36 fXraw fYraw
  by_cases hk : 0 ≤ k
  · by_cases hx : 0 < x ∧ x < 1
    · by_cases hy : 0 < y
      · rw [ite_eq_left ⟨hx.1, hx.2, hy⟩, ite_eq_left hx, ite_eq_left hy,
          ← ENNReal.ofReal_mul (mul_nonneg hk (Real.exp_pos (-x)).le)]
        congr 1
        have hexp : Real.exp (-x) * Real.exp (-y) = Real.exp (-(x + y)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← hexp]
        ring
      · rw [ite_eq_right (by rintro ⟨_, _, h⟩; exact hy h), ite_eq_right hy]
        simp
    · rw [ite_eq_right (by rintro ⟨h1, h2, _⟩; exact hx ⟨h1, h2⟩), ite_eq_right hx]
      simp
  · have hkneg : k < 0 := lt_of_not_ge hk
    by_cases hx : 0 < x ∧ x < 1
    · by_cases hy : 0 < y
      · have hneg : k * Real.exp (-(x + y)) < 0 :=
          mul_neg_of_neg_of_pos hkneg (Real.exp_pos (-(x + y)))
        have hnegx : k * Real.exp (-x) < 0 :=
          mul_neg_of_neg_of_pos hkneg (Real.exp_pos (-x))
        rw [ite_eq_left ⟨hx.1, hx.2, hy⟩, ite_eq_left hx, ite_eq_left hy,
          ENNReal.ofReal_eq_zero.mpr hneg.le,
          ENNReal.ofReal_eq_zero.mpr hnegx.le]
        simp
      · rw [ite_eq_right (by rintro ⟨_, _, h⟩; exact hy h), ite_eq_right hy]
        simp
    · rw [ite_eq_right (by rintro ⟨h1, h2, _⟩; exact hx ⟨h1, h2⟩), ite_eq_right hx]
      simp

private lemma jointMeasure36_eq_prod (k : ℝ) :
    jointMeasure36 k = (μX k).prod μY := by
  unfold jointMeasure36 μX μY
  rw [prod_withDensity (Measurable.ennreal_ofReal (fXraw_measurable k))
    (Measurable.ennreal_ofReal fYraw_measurable), ← Measure.volume_eq_prod ℝ ℝ]
  apply withDensity_congr_ae
  filter_upwards with p
  exact jointPDF36_factor k p.1 p.2

private lemma integral_exp_neg_Ioo :
    (∫ x in Set.Ioo (0 : ℝ) 1, Real.exp (-x)) = 1 - Real.exp (-1) := by
  have hconv : (∫ x in Set.Ioo (0 : ℝ) 1, Real.exp (-x)) =
      ∫ x in (0 : ℝ)..1, Real.exp (-x) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [hconv, intervalIntegral.integral_comp_neg (f := Real.exp), integral_exp]
  norm_num

private lemma integral_exp_neg_Ioc (u : ℝ) (hu : 0 ≤ u) :
    (∫ y in Set.Ioc (0 : ℝ) u, Real.exp (-y)) = 1 - Real.exp (-u) := by
  rw [← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_comp_neg (f := Real.exp), integral_exp]
  norm_num

private lemma one_sub_exp_neg_one_pos : 0 < 1 - Real.exp (-1) := by
  have hlt : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  linarith

private lemma kValue36_eq : kValue36 = 1 / (1 - Real.exp (-1)) := rfl

private lemma kValue36_pos : 0 < kValue36 := by
  rw [kValue36_eq]
  exact one_div_pos.mpr one_sub_exp_neg_one_pos

private lemma μY_prob : IsProbabilityMeasure μY := by
  rw [isProbabilityMeasure_iff_real]
  unfold μY
  rw [volume_withDensity_ofReal_real_apply fYraw_nonneg fYraw_measurable MeasurableSet.univ,
    setIntegral_univ]
  have hfun : fYraw = (Set.Ioi (0 : ℝ)).indicator (fun y => Real.exp (-y)) := by
    funext y
    unfold fYraw
    by_cases hy : 0 < y
    · rw [ite_eq_left hy, Set.indicator_of_mem hy]
    · rw [ite_eq_right hy, Set.indicator_of_notMem hy]
  rw [hfun, integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi_zero]

private instance instIsProbabilityMeasureμY : IsProbabilityMeasure μY := μY_prob

private lemma μX_mass (c : ℝ) (hc : 0 ≤ c) :
    (μX c).real Set.univ = c * (1 - Real.exp (-1)) := by
  unfold μX
  rw [volume_withDensity_ofReal_real_apply (fXraw_nonneg c hc) (fXraw_measurable c)
      MeasurableSet.univ, setIntegral_univ]
  have hfun : fXraw c =
      (Set.Ioo (0 : ℝ) 1).indicator (fun x => c * Real.exp (-x)) := by
    funext x
    unfold fXraw
    by_cases hx : 0 < x ∧ x < 1
    · rw [ite_eq_left hx, Set.indicator_of_mem hx]
    · rw [ite_eq_right hx, Set.indicator_of_notMem hx]
  rw [hfun, integral_indicator measurableSet_Ioo, integral_const_mul,
    integral_exp_neg_Ioo]

private lemma μX_kValue_prob : IsProbabilityMeasure (μX kValue36) := by
  rw [isProbabilityMeasure_iff_real]
  rw [μX_mass kValue36 kValue36_pos.le]
  rw [kValue36_eq]
  have hne : 1 - Real.exp (-1) ≠ 0 := ne_of_gt one_sub_exp_neg_one_pos
  field_simp [hne]

private instance instIsProbabilityMeasureμXk : IsProbabilityMeasure (μX kValue36) :=
  μX_kValue_prob

private lemma jointMeasure36_kValue_prob : IsProbabilityMeasure (jointMeasure36 kValue36) := by
  rw [jointMeasure36_eq_prod kValue36]
  haveI : IsProbabilityMeasure (μX kValue36) := μX_kValue_prob
  haveI : IsProbabilityMeasure μY := μY_prob
  infer_instance

private lemma jointMeasure36_k_unique (k : ℝ) (hP : IsProbabilityMeasure (jointMeasure36 k)) :
    k = kValue36 := by
  have hprod_prob : IsProbabilityMeasure ((μX k).prod μY) := by
    rw [← jointMeasure36_eq_prod k]
    exact hP
  have hXuniv : (μX k) Set.univ = 1 := by
    have hprod_univ : ((μX k).prod μY) Set.univ = 1 := hprod_prob.measure_univ
    have hset : (Set.univ : Set (ℝ × ℝ)) = (Set.univ : Set ℝ) ×ˢ Set.univ := by
      ext p
      simp
    rw [hset, Measure.prod_prod, μY_prob.measure_univ, mul_one] at hprod_univ
    exact hprod_univ
  by_cases hk : k ≤ 0
  · exfalso
    have hzero : (fun x : ℝ => ENNReal.ofReal (fXraw k x)) = fun _ => 0 := by
      funext x
      unfold fXraw
      by_cases hx : 0 < x ∧ x < 1
      · rw [ite_eq_left hx]
        exact ENNReal.ofReal_eq_zero.mpr
          (mul_nonpos_of_nonpos_of_nonneg hk (Real.exp_pos (-x)).le)
      · rw [ite_eq_right hx]
        simp
    have h0univ : (μX k) Set.univ = 0 := by
      unfold μX
      rw [withDensity_apply _ MeasurableSet.univ, hzero]
      simp
    rw [h0univ] at hXuniv
    exact absurd hXuniv (by norm_num)
  · have hkpos : 0 < k := lt_of_not_ge hk
    have hreal : (μX k).real Set.univ = 1 := by
      rw [Measure.real_def, hXuniv]
      simp
    rw [μX_mass k hkpos.le] at hreal
    rw [kValue36_eq]
    have hne : 1 - Real.exp (-1) ≠ 0 := ne_of_gt one_sub_exp_neg_one_pos
    field_simp [hne]
    linarith

private lemma marginalX36_eq (x : ℝ) : marginalX36 x = fX36 x := by
  unfold marginalX36
  by_cases hx : 0 < x ∧ x < 1
  · unfold fX36
    rw [ite_eq_left hx]
    have hfun : (fun y : ℝ => jointPDF36 kValue36 x y) =
        (Set.Ioi (0 : ℝ)).indicator
          (fun y => kValue36 * Real.exp (-x) * Real.exp (-y)) := by
      funext y
      unfold jointPDF36
      by_cases hy : 0 < y
      · rw [ite_eq_left ⟨hx.1, hx.2, hy⟩, Set.indicator_of_mem hy]
        have hexp : Real.exp (-(x + y)) = Real.exp (-x) * Real.exp (-y) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      · rw [ite_eq_right (by rintro ⟨_, _, h⟩; exact hy h),
          Set.indicator_of_notMem hy]
    rw [hfun, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_exp_neg_Ioi_zero, mul_one, kValue36_eq]
    have hne : 1 - Real.exp (-1) ≠ 0 := ne_of_gt one_sub_exp_neg_one_pos
    field_simp [hne]
  · unfold fX36
    rw [ite_eq_right hx]
    have hzero : (fun y : ℝ => jointPDF36 kValue36 x y) = fun _ => 0 := by
      funext y
      unfold jointPDF36
      have hnot : ¬ (0 < x ∧ x < 1 ∧ 0 < y) := by
        rintro ⟨h1, h2, _⟩
        exact hx ⟨h1, h2⟩
      rw [ite_eq_right hnot]
    rw [hzero]
    simp

private lemma marginalY36_eq (y : ℝ) : marginalY36 y = fY36 y := by
  unfold marginalY36
  by_cases hy : 0 < y
  · unfold fY36
    rw [ite_eq_left hy]
    have hfun : (fun x : ℝ => jointPDF36 kValue36 x y) =
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun x => kValue36 * Real.exp (-y) * Real.exp (-x)) := by
      funext x
      unfold jointPDF36
      by_cases hx : 0 < x ∧ x < 1
      · rw [ite_eq_left ⟨hx.1, hx.2, hy⟩, Set.indicator_of_mem hx]
        have hexp : Real.exp (-(x + y)) = Real.exp (-y) * Real.exp (-x) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      · rw [ite_eq_right (by rintro ⟨h1, h2, _⟩; exact hx ⟨h1, h2⟩),
          Set.indicator_of_notMem hx]
    rw [hfun, integral_indicator measurableSet_Ioo, integral_const_mul,
      integral_exp_neg_Ioo, kValue36_eq]
    have hne : 1 - Real.exp (-1) ≠ 0 := ne_of_gt one_sub_exp_neg_one_pos
    field_simp [hne]
  · unfold fY36
    rw [ite_eq_right hy]
    have hzero : (fun x : ℝ => jointPDF36 kValue36 x y) = fun _ => 0 := by
      funext x
      unfold jointPDF36
      have hnot : ¬ (0 < x ∧ x < 1 ∧ 0 < y) := by
        rintro ⟨_, _, h⟩
        exact hy h
      rw [ite_eq_right hnot]
    rw [hzero]
    simp

private lemma μY_real_Iic (u : ℝ) :
    μY.real (Set.Iic u) = if u < 0 then 0 else 1 - Real.exp (-u) := by
  unfold μY
  rw [volume_withDensity_ofReal_real_apply fYraw_nonneg fYraw_measurable measurableSet_Iic]
  by_cases hu : u < 0
  · rw [ite_eq_left hu]
    have hzero : ∀ y ∈ Set.Iic u, fYraw y = 0 := by
      intro y hy
      unfold fYraw
      rw [Set.mem_Iic] at hy
      have hnot : ¬ 0 < y := by
        linarith [hy, hu]
      rw [ite_eq_right hnot]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero
  · rw [ite_eq_right hu]
    have hu0 : (0 : ℝ) ≤ u := le_of_not_gt hu
    have hfun : fYraw = (Set.Ioi (0 : ℝ)).indicator (fun y => Real.exp (-y)) := by
      funext y
      unfold fYraw
      by_cases hy : 0 < y
      · rw [ite_eq_left hy, Set.indicator_of_mem hy]
      · rw [ite_eq_right hy, Set.indicator_of_notMem hy]
    rw [hfun, setIntegral_indicator measurableSet_Ioi]
    have hset : Set.Iic u ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) u := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1⟩
    rw [hset, integral_exp_neg_Ioc u hu0]

private lemma μX_kValue_real_Iic (u : ℝ) :
    (μX kValue36).real (Set.Iic u) =
      if u < 0 then 0
      else if u < 1 then (1 - Real.exp (-u)) / (1 - Real.exp (-1))
      else 1 := by
  unfold μX
  rw [volume_withDensity_ofReal_real_apply (fXraw_nonneg kValue36 kValue36_pos.le)
    (fXraw_measurable kValue36) measurableSet_Iic]
  by_cases hu0 : u < 0
  · rw [ite_eq_left hu0]
    have hzero : ∀ x ∈ Set.Iic u, fXraw kValue36 x = 0 := by
      intro x hx
      unfold fXraw
      rw [Set.mem_Iic] at hx
      have hnot : ¬ (0 < x ∧ x < 1) := by
        rintro ⟨hx0, _⟩
        linarith [hx, hu0]
      rw [ite_eq_right hnot]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero
  · rw [ite_eq_right hu0]
    have hu0le : (0 : ℝ) ≤ u := le_of_not_gt hu0
    have hfun : fXraw kValue36 =
        (Set.Ioo (0 : ℝ) 1).indicator (fun x => kValue36 * Real.exp (-x)) := by
      funext x
      unfold fXraw
      by_cases hx : 0 < x ∧ x < 1
      · rw [ite_eq_left hx, Set.indicator_of_mem hx]
      · rw [ite_eq_right hx, Set.indicator_of_notMem hx]
    rw [hfun, setIntegral_indicator measurableSet_Ioo]
    by_cases hu1 : u < 1
    · rw [ite_eq_left hu1]
      have hset : Set.Iic u ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) u := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        constructor
        · rintro ⟨h1, h2, _⟩
          exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h2, h1, lt_of_le_of_lt h2 hu1⟩
      rw [hset, integral_const_mul, integral_exp_neg_Ioc u hu0le, kValue36_eq]
      have hne : 1 - Real.exp (-1) ≠ 0 := ne_of_gt one_sub_exp_neg_one_pos
      field_simp [hne]
    · rw [ite_eq_right hu1]
      have hset : Set.Iic u ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo]
        constructor
        · rintro ⟨_, h1, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨le_trans (le_of_lt h2) (le_of_not_gt hu1), h1, h2⟩
      rw [hset, integral_const_mul, integral_exp_neg_Ioo, kValue36_eq]
      have hne : 1 - Real.exp (-1) ≠ 0 := ne_of_gt one_sub_exp_neg_one_pos
      field_simp [hne]

private lemma independent_fst_snd :
    IndepFun (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => p.2) (jointMeasure36 kValue36) := by
  rw [jointMeasure36_eq_prod kValue36]
  have h := indepFun_prod (μ := μX kValue36) (ν := μY)
    (X := id) (Y := id) measurable_id measurable_id
  simpa [Function.comp_def] using h

private lemma maxLaw36_real_Iic (u : ℝ) :
    maxLaw36.real (Set.Iic u) = cdfZ36 u := by
  unfold maxLaw36 cdfZ36
  have hmeas_max : Measurable (fun p : ℝ × ℝ => max p.1 p.2) :=
    measurable_fst.max measurable_snd
  rw [map_measureReal_apply hmeas_max measurableSet_Iic]
  have hpre : (fun p : ℝ × ℝ => max p.1 p.2) ⁻¹' Set.Iic u =
      Set.Iic u ×ˢ Set.Iic u := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_prod]
    constructor
    · intro h
      exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩
    · rintro ⟨h1, h2⟩
      exact max_le h1 h2
  rw [hpre, jointMeasure36_eq_prod kValue36, measureReal_prod_prod,
    μY_real_Iic, μX_kValue_real_Iic]
  by_cases hu0 : u < 0
  · rw [ite_eq_left hu0, ite_eq_left hu0, ite_eq_left hu0]
    ring
  · by_cases hu1 : u < 1
    · rw [ite_eq_right hu0, ite_eq_right hu0, ite_eq_right hu0,
        ite_eq_left hu1, ite_eq_left hu1]
      have hne : 1 - Real.exp (-1) ≠ 0 := ne_of_gt one_sub_exp_neg_one_pos
      field_simp [hne]
    · rw [ite_eq_right hu0, ite_eq_right hu0, ite_eq_right hu0,
        ite_eq_right hu1, ite_eq_right hu1]
      ring

theorem p3_6 : p3_6_stmt := by
  refine ⟨jointMeasure36_kValue_prob, jointMeasure36_k_unique, marginalX36_eq, marginalY36_eq,
    independent_fst_snd, maxLaw36_real_Iic⟩

end

end awesome_exams.ma212.midterm.y2021_spring.p3_6
