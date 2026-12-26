module

public import awesome_exams.ma212.midterm.y2022_fall.p3_4.statement
import Aesop.Main
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.Separation.CompletelyRegular

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_4

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma densityX34_nonneg (k : ℝ) (hk : 0 ≤ k) (x : ℝ) :
    0 ≤ densityX34 k x := by
  unfold densityX34
  split_ifs with h
  · exact mul_nonneg hk (sq_nonneg x)
  · rfl

private lemma measurable_densityX34 (k : ℝ) : Measurable (densityX34 k) := by
  unfold densityX34
  exact Measurable.ite
    ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const))
    (by fun_prop) measurable_const

private lemma densityX34_indicator (k : ℝ) :
    densityX34 k = (Set.Ico (0 : ℝ) 3).indicator (fun x => k * x ^ 2) := by
  funext x
  unfold densityX34
  by_cases hx : 0 ≤ x ∧ x < 3
  · rw [if_pos hx, Set.indicator_of_mem]
    exact hx
  · rw [if_neg hx, Set.indicator_of_notMem]
    exact hx

private lemma integrable_densityX34 (k : ℝ) : Integrable (densityX34 k) volume := by
  rw [densityX34_indicator k, integrable_indicator_iff measurableSet_Ico]
  have hcont : Continuous (fun x : ℝ => k * x ^ 2) := by fun_prop
  have hIcc : IntegrableOn (fun x : ℝ => k * x ^ 2) (Set.Icc (0 : ℝ) 3) volume :=
    hcont.integrableOn_Icc
  exact (integrableOn_Icc_iff_integrableOn_Ico).mp hIcc

private lemma integral_densityX34_Ico (k : ℝ) :
    ∫ x in Set.Ico (0 : ℝ) 3, k * x ^ 2 ∂volume = 9 * k := by
  calc ∫ x in Set.Ico (0 : ℝ) 3, k * x ^ 2 ∂volume
      = ∫ x in Set.Ioo (0 : ℝ) 3, k * x ^ 2 ∂volume := integral_Ico_eq_integral_Ioo
    _ = ∫ x in Set.Ioc (0 : ℝ) 3, k * x ^ 2 ∂volume :=
        (integral_Ioc_eq_integral_Ioo).symm
    _ = ∫ x in (0 : ℝ)..3, k * x ^ 2 :=
        (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3)).symm
    _ = 9 * k := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        norm_num
        ring

private lemma integral_density34_norm (k : ℝ) :
    (∫ x in (0 : ℝ)..3, k * x ^ 2) = 9 * k := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

private lemma measureX34_total (k : ℝ) :
    measureX34 k Set.univ = if 0 ≤ k then ENNReal.ofReal (9 * k) else 0 := by
  by_cases hk : 0 ≤ k
  · rw [if_pos hk]
    unfold measureX34
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hconv := ofReal_integral_eq_lintegral_ofReal
      (μ := volume) (f := densityX34 k) (integrable_densityX34 k)
      (ae_of_all _ (fun x => densityX34_nonneg k hk x))
    rw [← hconv]
    congr 1
    rw [densityX34_indicator k, integral_indicator measurableSet_Ico]
    exact integral_densityX34_Ico k
  · rw [if_neg hk]
    unfold measureX34
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hzero : ∀ x : ℝ, ENNReal.ofReal (densityX34 k x) = 0 := by
      intro x
      unfold densityX34
      split_ifs with h
      · have hkneg : k < 0 := lt_of_not_ge hk
        exact ENNReal.ofReal_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hkneg) (sq_nonneg x))
      · simp
    simp [hzero]

private lemma measureX34_isProb_iff (k : ℝ) :
    IsProbabilityMeasure (measureX34 k) ↔ k = 1 / 9 := by
  rw [isProbabilityMeasure_iff, measureX34_total]
  by_cases hk : 0 ≤ k
  · rw [if_pos hk, ENNReal.ofReal_eq_one]
    constructor <;> intro h <;> linarith
  · rw [if_neg hk]
    constructor
    · intro h
      exact absurd h zero_ne_one
    · intro h
      linarith

private lemma measureX34_ninth_prob : IsProbabilityMeasure (measureX34 (1 / 9)) :=
  (measureX34_isProb_iff (1 / 9)).mpr rfl

private lemma measurable_mapY34 : Measurable mapY34 := by
  unfold mapY34
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iio measurable_id measurable_const)

private lemma measureX34_ninth_real_of_measurable (A : Set ℝ) (hA : MeasurableSet A) :
    (measureX34 (1 / 9)).real A = ∫ x in A, densityX34 (1 / 9) x := by
  unfold measureX34
  rw [withDensity_real_apply_eq_integral
    (f := fun x : ℝ => ENNReal.ofReal (densityX34 (1 / 9) x)) (s := A)
    (Measurable.ennreal_ofReal (measurable_densityX34 (1 / 9))).aemeasurable
    (ae_of_all _ (fun x _ => ENNReal.ofReal_lt_top))
    hA.nullMeasurableSet]
  apply setIntegral_congr_fun hA
  intro x _
  exact ENNReal.toReal_ofReal (densityX34_nonneg (1 / 9) (by norm_num) x)

private lemma integral_density_ninth_Ioc_one_y (y : ℝ) (hy : 1 ≤ y) (hy3 : y < 3) :
    ∫ x in Set.Ioc (1 : ℝ) y, densityX34 (1 / 9) x = (y ^ 3 - 1) / 27 := by
  have hset : Set.Ioc (1 : ℝ) y ⊆ Set.Ico (0 : ℝ) 3 := by
    intro x hx
    simp only [Set.mem_Ioc, Set.mem_Ico] at hx ⊢
    constructor <;> linarith [hx.1, hx.2, hy3]
  have hcongr : ∫ x in Set.Ioc (1 : ℝ) y, densityX34 (1 / 9) x =
      ∫ x in Set.Ioc (1 : ℝ) y, (1 / 9 : ℝ) * x ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hx' : 0 ≤ x ∧ x < 3 := hset hx
    unfold densityX34
    rw [if_pos hx']
  rw [hcongr, ← intervalIntegral.integral_of_le hy]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

private lemma integral_density_ninth_Ici_two :
    ∫ x in Set.Ici (2 : ℝ), densityX34 (1 / 9) x = 19 / 27 := by
  rw [densityX34_indicator (1 / 9), setIntegral_indicator measurableSet_Ico]
  have hset : Set.Ici (2 : ℝ) ∩ Set.Ico (0 : ℝ) 3 = Set.Ico (2 : ℝ) 3 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
    constructor
    · rintro ⟨h2, _, h3⟩
      exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨h2, by linarith, h3⟩
  rw [hset]
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3),
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private lemma integral_density_ninth_Iio_two :
    ∫ x in Set.Iio (2 : ℝ), densityX34 (1 / 9) x = 8 / 27 := by
  rw [densityX34_indicator (1 / 9), setIntegral_indicator measurableSet_Ico]
  have hset : Set.Iio (2 : ℝ) ∩ Set.Ico (0 : ℝ) 3 = Set.Ico (0 : ℝ) 2 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨h2, h0, _⟩
      exact ⟨h0, h2⟩
    · rintro ⟨h0, h2⟩
      exact ⟨h2, h0, by linarith⟩
  rw [hset]
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private lemma preimage_mapY34_Iic (y : ℝ) :
    mapY34 ⁻¹' Set.Iic y =
      if y < 1 then (∅ : Set ℝ)
      else if y < 2 then Set.Ici (2 : ℝ) ∪ Set.Ioc (1 : ℝ) y
      else Set.univ := by
  by_cases hy1 : y < 1
  · rw [if_pos hy1]
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
    unfold mapY34
    split_ifs with hx1 hx2
    · linarith
    · linarith
    · linarith
  · rw [if_neg hy1]
    by_cases hy2 : y < 2
    · rw [if_pos hy2]
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_Ici, Set.mem_Ioc]
      unfold mapY34
      split_ifs with hx1 hx2
      · constructor
        · intro h
          linarith
        · rintro (h | ⟨h, _⟩) <;> linarith
      · constructor
        · intro h
          exact Or.inr ⟨by linarith, h⟩
        · rintro (h | ⟨_, h⟩)
          · linarith
          · exact h
      · constructor
        · intro _
          exact Or.inl (le_of_not_gt hx2)
        · intro _
          linarith
    · rw [if_neg hy2]
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      unfold mapY34
      split_ifs with hx1 hx2 <;> linarith

theorem p3_4_1 : p3_4_1_stmt := by
  constructor
  · intro k h
    rw [integral_density34_norm] at h
    linarith
  · exact measureX34_isProb_iff

theorem p3_4_2 : p3_4_2_stmt := by
  haveI : IsProbabilityMeasure (measureX34 (1 / 9)) := measureX34_ninth_prob
  refine ⟨?_, ?_⟩
  · unfold lawY34
    infer_instance
  · intro y
    unfold lawY34
    rw [map_measureReal_apply measurable_mapY34 measurableSet_Iic, preimage_mapY34_Iic]
    by_cases hy1 : y < 1
    · rw [if_pos hy1, measureReal_empty, cdfY34, if_pos hy1]
    · rw [if_neg hy1]
      by_cases hy2 : y < 2
      · rw [if_pos hy2]
        have hIci2 : (measureX34 (1 / 9)).real (Set.Ici (2 : ℝ)) = 19 / 27 := by
          rw [measureX34_ninth_real_of_measurable _ measurableSet_Ici]
          exact integral_density_ninth_Ici_two
        have hIoc : (measureX34 (1 / 9)).real (Set.Ioc (1 : ℝ) y) =
            (y ^ 3 - 1) / 27 := by
          rw [measureX34_ninth_real_of_measurable _ measurableSet_Ioc]
          exact integral_density_ninth_Ioc_one_y y (le_of_not_gt hy1) (by linarith)
        have hdisj : Disjoint (Set.Ici (2 : ℝ)) (Set.Ioc (1 : ℝ) y) := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          simp only [Set.mem_Ici] at hx1
          simp only [Set.mem_Ioc] at hx2
          linarith [hx2.2]
        rw [measureReal_union hdisj measurableSet_Ioc, hIci2, hIoc, cdfY34,
          if_neg hy1, if_pos hy2]
        ring
      · rw [if_neg hy2, probReal_univ, cdfY34, if_neg hy1, if_neg hy2]

theorem p3_4_3 : p3_4_3_stmt := by
  unfold p3_4_3_stmt
  haveI : IsProbabilityMeasure (measureX34 (1 / 9)) := measureX34_ninth_prob
  have hset : {x : ℝ | x ≤ mapY34 x} = Set.Iio (2 : ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    unfold mapY34
    split_ifs with hx1 hx2
    · constructor <;> intro _ <;> linarith
    · constructor <;> intro _ <;> linarith
    · constructor <;> intro h <;> linarith
  rw [hset, measureX34_ninth_real_of_measurable _ measurableSet_Iio]
  exact integral_density_ninth_Iio_two

theorem p3_4 : p3_4_stmt := ⟨p3_4_1, p3_4_2, p3_4_3⟩

end

end awesome_exams.ma212.midterm.y2022_fall.p3_4
