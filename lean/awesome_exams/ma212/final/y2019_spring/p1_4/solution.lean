module

public import awesome_exams.ma212.final.y2019_spring.p1_4.statement
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Aesop.Main
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2019_spring.p1_4

open MeasureTheory
open scoped NNReal

private lemma stdNormal_isProbability : IsProbabilityMeasure stdNormal := by
  unfold stdNormal
  infer_instance

public section

private lemma stdNormal_nullSingleton : NullSingletonClass stdNormal := by
  unfold stdNormal
  exact ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)

private lemma stdNormal_isOpenPos : Measure.IsOpenPosMeasure stdNormal := by
  unfold stdNormal
  have h : volume ≪ ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0) :=
    ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
  exact MeasureTheory.Measure.AbsolutelyContinuous.isOpenPosMeasure h

private lemma stdNormal_map_neg : stdNormal.map (fun x : ℝ => -x) = stdNormal := by
  unfold stdNormal
  simpa using ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))

private lemma stdNormal_cdf_strictMono :
    StrictMono (fun a : ℝ => stdNormal.real (Set.Iic a)) := by
  haveI : IsProbabilityMeasure stdNormal := stdNormal_isProbability
  haveI : NullSingletonClass stdNormal := stdNormal_nullSingleton
  intro a b hab
  haveI : Measure.IsOpenPosMeasure stdNormal := stdNormal_isOpenPos
  have hIoo_pos : 0 < stdNormal.real (Set.Ioo a b) := by
    have h : 0 < stdNormal (Set.Ioo a b) := (Measure.measure_Ioo_pos stdNormal).mpr hab
    rw [measureReal_def]
    exact ENNReal.toReal_pos (ne_of_gt h) (measure_ne_top _ _)
  have hdiff_set : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · intro h
      exact ⟨not_le.mp h.2, h.1⟩
    · intro h
      exact ⟨h.2, not_le.mpr h.1⟩
  have hIoc_pos : 0 < stdNormal.real (Set.Ioc a b) := by
    have hsubset : Set.Ioo a b ⊆ Set.Ioc a b := Set.Ioo_subset_Ioc_self
    have hle := measureReal_mono (μ := stdNormal) hsubset
    linarith
  have hdiff := measureReal_sdiff (μ := stdNormal)
    (s₁ := Set.Iic b) (s₂ := Set.Iic a)
    (fun x hx => le_trans hx hab.le) measurableSet_Iic
  rw [hdiff_set] at hdiff
  linarith

private lemma stdNormal_upperTail_eq_one_sub_cdf (a : ℝ) :
    stdNormal.real (Set.Ioi a) = 1 - stdNormal.real (Set.Iic a) := by
  haveI : IsProbabilityMeasure stdNormal := stdNormal_isProbability
  have htot := measureReal_add_measureReal_compl
    (μ := stdNormal) (s := Set.Iic a) measurableSet_Iic
  rw [Set.compl_Iic] at htot
  rw [probReal_univ] at htot
  linarith

private lemma stdNormal_Ioo_neg_eq (a : ℝ) (ha : 0 < a) :
    stdNormal.real (Set.Ioo (-a) a) = 2 * stdNormal.real (Set.Iic a) - 1 := by
  haveI : IsProbabilityMeasure stdNormal := stdNormal_isProbability
  haveI : NullSingletonClass stdNormal := stdNormal_nullSingleton
  have hIio : stdNormal.real (Set.Iio a) = stdNormal.real (Set.Iic a) :=
    measureReal_congr MeasureTheory.Iio_ae_eq_Iic
  have hIic_neg : stdNormal.real (Set.Iic (-a)) = stdNormal.real (Set.Iio (-a)) :=
    (measureReal_congr MeasureTheory.Iio_ae_eq_Iic).symm
  have hsymm : stdNormal.real (Set.Iio (-a)) = stdNormal.real (Set.Ioi a) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi a = Set.Iio (-a) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    calc stdNormal.real (Set.Iio (-a))
        = stdNormal.real ((fun x : ℝ => -x) ⁻¹' Set.Ioi a) := by rw [hpre]
      _ = (stdNormal.map (fun x : ℝ => -x)).real (Set.Ioi a) :=
          (MeasureTheory.map_measureReal_apply
            (by fun_prop : Measurable fun x : ℝ => -x) measurableSet_Ioi).symm
      _ = stdNormal.real (Set.Ioi a) := by rw [stdNormal_map_neg]
  have hunion : Set.Iio a = Set.Iic (-a) ∪ Set.Ioo (-a) a := by
    ext x
    simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
    constructor
    · intro h
      by_cases hx : x ≤ -a
      · exact Or.inl hx
      · exact Or.inr ⟨lt_of_not_ge hx, h⟩
    · rintro (h | h)
      · linarith
      · linarith
  have hdisj : Disjoint (Set.Iic (-a)) (Set.Ioo (-a) a) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Iic, Set.mem_Ioo] at hx1 hx2
    linarith [hx1, hx2.1]
  have hunion_real := measureReal_union (μ := stdNormal) hdisj measurableSet_Ioo
  rw [← hunion] at hunion_real
  have hcdf_compl := stdNormal_upperTail_eq_one_sub_cdf a
  linarith

private lemma probAbsLt_eq_of_pos (x : ℝ) (hx : 0 < x) :
    probAbsLt x = 2 * stdNormal.real (Set.Iic x) - 1 := by
  unfold probAbsLt
  have hset : {t : ℝ | |t| < x} = Set.Ioo (-x) x := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, abs_lt]
  rw [hset]
  exact stdNormal_Ioo_neg_eq x hx

private lemma probAbsLt_eq_zero_of_nonpos (x : ℝ) (hx : x ≤ 0) :
    probAbsLt x = 0 := by
  unfold probAbsLt
  have hset : {t : ℝ | |t| < x} = ∅ := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    linarith [abs_nonneg t]
  rw [hset, measureReal_empty]

theorem p1_4 : p1_4_stmt := by
  intro α x z hα0 hα1 hpx huz
  have hxpos : 0 < x := by
    by_contra hnot
    have hxle : x ≤ 0 := le_of_not_gt hnot
    have h0 := probAbsLt_eq_zero_of_nonpos x hxle
    rw [hpx] at h0
    linarith
  have huz' : stdNormal.real (Set.Ioi z) = (1 - α) / 2 := by
    simpa [upperTail] using huz
  have hcdf_eq : stdNormal.real (Set.Iic x) = stdNormal.real (Set.Iic z) := by
    have h1 : 2 * stdNormal.real (Set.Iic x) - 1 = α := by
      rw [← probAbsLt_eq_of_pos x hxpos, hpx]
    have h2 : 1 - stdNormal.real (Set.Iic z) = (1 - α) / 2 := by
      rw [← stdNormal_upperTail_eq_one_sub_cdf z]
      exact huz'
    linarith
  rcases lt_trichotomy x z with hlt | heq | hgt
  · have := stdNormal_cdf_strictMono hlt
    linarith
  · exact heq
  · have := stdNormal_cdf_strictMono hgt
    linarith

end

end awesome_exams.ma212.final.y2019_spring.p1_4
