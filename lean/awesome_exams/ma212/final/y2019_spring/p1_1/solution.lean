module

public import awesome_exams.ma212.final.y2019_spring.p1_1.statement
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Aesop.Main
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2019_spring.p1_1

open MeasureTheory
open scoped NNReal

public section

private noncomputable def stdN : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)

private lemma stdN_isProbability : IsProbabilityMeasure stdN := by
  unfold stdN
  infer_instance

private lemma stdN_nullSingleton : NullSingletonClass stdN := by
  unfold stdN
  exact ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)

private lemma stdN_isOpenPos : Measure.IsOpenPosMeasure stdN := by
  unfold stdN
  have h : volume ≪ ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0) :=
    ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
  exact MeasureTheory.Measure.AbsolutelyContinuous.isOpenPosMeasure h

private lemma stdN_cdf_strictMono :
    StrictMono (fun a : ℝ => stdN.real (Set.Iic a)) := by
  haveI : IsProbabilityMeasure stdN := stdN_isProbability
  haveI : NullSingletonClass stdN := stdN_nullSingleton
  intro a b hab
  haveI : Measure.IsOpenPosMeasure stdN := stdN_isOpenPos
  have hIoo_pos : 0 < stdN.real (Set.Ioo a b) := by
    have h : 0 < stdN (Set.Ioo a b) := (Measure.measure_Ioo_pos stdN).mpr hab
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
  have hIoc_pos : 0 < stdN.real (Set.Ioc a b) := by
    have hsubset : Set.Ioo a b ⊆ Set.Ioc a b := Set.Ioo_subset_Ioc_self
    have hle := measureReal_mono (μ := stdN) hsubset
    linarith
  have hdiff := measureReal_sdiff (μ := stdN)
    (s₁ := Set.Iic b) (s₂ := Set.Iic a)
    (fun x hx => le_trans hx hab.le) measurableSet_Iic
  rw [hdiff_set] at hdiff
  linarith

private lemma stdN_cdf_le_one (a : ℝ) : stdN.real (Set.Iic a) ≤ 1 := by
  haveI : IsProbabilityMeasure stdN := stdN_isProbability
  have hle := measureReal_mono (μ := stdN) (Set.subset_univ (Set.Iic a))
  rw [probReal_univ] at hle
  exact hle

private lemma stdN_map_neg : stdN.map (fun x : ℝ => -x) = stdN := by
  unfold stdN
  simpa using ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))

private lemma stdN_upperTail_eq_one_sub_cdf (a : ℝ) :
    stdN.real (Set.Ioi a) = 1 - stdN.real (Set.Iic a) := by
  haveI : IsProbabilityMeasure stdN := stdN_isProbability
  have htot := measureReal_add_measureReal_compl
    (μ := stdN) (s := Set.Iic a) measurableSet_Iic
  rw [Set.compl_Iic] at htot
  rw [probReal_univ] at htot
  linarith

private lemma stdN_Ioo_neg_eq (a : ℝ) (ha : 0 < a) :
    stdN.real (Set.Ioo (-a) a) = 2 * stdN.real (Set.Iic a) - 1 := by
  haveI : IsProbabilityMeasure stdN := stdN_isProbability
  haveI : NullSingletonClass stdN := stdN_nullSingleton
  have hIio : stdN.real (Set.Iio a) = stdN.real (Set.Iic a) :=
    measureReal_congr MeasureTheory.Iio_ae_eq_Iic
  have hIic_neg : stdN.real (Set.Iic (-a)) = stdN.real (Set.Iio (-a)) :=
    (measureReal_congr MeasureTheory.Iio_ae_eq_Iic).symm
  have hsymm : stdN.real (Set.Iio (-a)) = stdN.real (Set.Ioi a) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi a = Set.Iio (-a) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    calc stdN.real (Set.Iio (-a))
        = stdN.real ((fun x : ℝ => -x) ⁻¹' Set.Ioi a) := by rw [hpre]
      _ = (stdN.map (fun x : ℝ => -x)).real (Set.Ioi a) :=
          (MeasureTheory.map_measureReal_apply
            (by fun_prop : Measurable fun x : ℝ => -x) measurableSet_Ioi).symm
      _ = stdN.real (Set.Ioi a) := by rw [stdN_map_neg]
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
  have hunion_real := measureReal_union (μ := stdN) hdisj measurableSet_Ioo
  rw [← hunion] at hunion_real
  have hcdf_compl := stdN_upperTail_eq_one_sub_cdf a
  linarith

private lemma gaussianReal_affine_map (μ : ℝ) (σ : ℝ≥0) :
    stdN.map (fun z : ℝ => μ + (σ : ℝ) * z) =
      ProbabilityTheory.gaussianReal μ (σ ^ 2) := by
  unfold stdN
  have h1 : (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)).map
      (fun z : ℝ => (σ : ℝ) * z)
      = ProbabilityTheory.gaussianReal 0 (σ ^ 2) := by
    have h := ProbabilityTheory.gaussianReal_map_const_mul
      (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (c := (σ : ℝ))
    have hv : NNReal.mk ((σ : ℝ) ^ 2) (sq_nonneg (σ : ℝ)) * (1 : ℝ≥0) = σ ^ 2 := by
      apply NNReal.coe_injective
      simp [NNReal.coe_mk]
    simpa [hv, mul_zero] using h
  calc (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)).map
        (fun z : ℝ => μ + (σ : ℝ) * z)
      = ((ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)).map
          (fun z : ℝ => (σ : ℝ) * z)).map (fun x : ℝ => μ + x) := by
        rw [Measure.map_map (g := fun x : ℝ => μ + x)
          (f := fun z : ℝ => (σ : ℝ) * z) (by fun_prop) (by fun_prop)]
        rfl
    _ = (ProbabilityTheory.gaussianReal 0 (σ ^ 2)).map (fun x : ℝ => μ + x) := by
        rw [h1]
    _ = ProbabilityTheory.gaussianReal (0 + μ) (σ ^ 2) :=
        ProbabilityTheory.gaussianReal_map_const_add
          (μ := (0 : ℝ)) (v := σ ^ 2) (y := μ)
    _ = ProbabilityTheory.gaussianReal μ (σ ^ 2) := by rw [zero_add]

private lemma probWithinOne_zero (μ : ℝ) : probWithinOne μ 0 = 1 := by
  unfold probWithinOne gaussianMeasure
  rw [show ((0 : ℝ≥0) ^ 2 : ℝ≥0) = 0 by norm_num]
  rw [ProbabilityTheory.gaussianReal_zero_var]
  have hmem : μ ∈ {x : ℝ | |x - μ| < 1} := by
    simp only [Set.mem_setOf_eq, sub_self, abs_zero]
    norm_num
  exact Measure.dirac_real_apply_of_mem hmem

private lemma probWithinOne_eq_of_pos (μ : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) :
    probWithinOne μ σ = 2 * stdN.real (Set.Iic (1 / (σ : ℝ))) - 1 := by
  unfold probWithinOne gaussianMeasure
  have hσR : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ
  rw [← gaussianReal_affine_map μ σ]
  have hset : {x : ℝ | |x - μ| < 1} = Set.Ioo (μ - 1) (μ + 1) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, abs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hs : MeasurableSet {x : ℝ | |x - μ| < 1} := hset ▸ measurableSet_Ioo
  have hpre : (fun z : ℝ => μ + (σ : ℝ) * z) ⁻¹' {x : ℝ | |x - μ| < 1}
      = Set.Ioo (-(1 / (σ : ℝ))) (1 / (σ : ℝ)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Ioo]
    have hsub : μ + (σ : ℝ) * z - μ = (σ : ℝ) * z := by ring
    rw [hsub, abs_mul, abs_of_pos hσR]
    constructor
    · intro h
      have hz : |z| < 1 / (σ : ℝ) := by
        rw [lt_div_iff₀ hσR]
        simpa [mul_comm] using h
      exact abs_lt.mp hz
    · intro hz
      have hz' : |z| < 1 / (σ : ℝ) := abs_lt.mpr hz
      rw [lt_div_iff₀ hσR] at hz'
      simpa [mul_comm] using hz'
  rw [map_measureReal_apply (by fun_prop : Measurable fun z : ℝ => μ + (σ : ℝ) * z) hs, hpre]
  have hapos : (0 : ℝ) < 1 / (σ : ℝ) := one_div_pos.mpr hσR
  exact stdN_Ioo_neg_eq (1 / (σ : ℝ)) hapos

private lemma probWithinOne_indep_mu (μ μ' : ℝ) (σ : ℝ≥0) :
    probWithinOne μ σ = probWithinOne μ' σ := by
  by_cases hσ : σ = 0
  · rw [hσ, probWithinOne_zero, probWithinOne_zero]
  · have hσpos : 0 < σ := pos_iff_ne_zero.mpr hσ
    rw [probWithinOne_eq_of_pos μ σ hσpos, probWithinOne_eq_of_pos μ' σ hσpos]

private lemma probWithinOne_le_one (μ : ℝ) (σ : ℝ≥0) :
    probWithinOne μ σ ≤ 1 := by
  by_cases hσ : σ = 0
  · rw [hσ, probWithinOne_zero]
  · have hσpos : 0 < σ := pos_iff_ne_zero.mpr hσ
    rw [probWithinOne_eq_of_pos μ σ hσpos]
    have hle := stdN_cdf_le_one (1 / (σ : ℝ))
    linarith

theorem p1_1 : p1_1_stmt := by
  intro μ1 μ2 σ1 σ2 h
  by_contra hnot
  have h21 : σ2 ≤ σ1 := le_of_not_gt hnot
  have hle : probWithinOne μ1 σ1 ≤ probWithinOne μ2 σ2 := by
    rw [probWithinOne_indep_mu μ1 μ2 σ1]
    rcases lt_or_eq_of_le h21 with hlt | heq
    · have hσ1pos : 0 < σ1 := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ σ2) hlt
      by_cases hσ2 : σ2 = 0
      · rw [hσ2, probWithinOne_zero]
        exact probWithinOne_le_one μ2 σ1
      · have hσ2pos : 0 < σ2 := pos_iff_ne_zero.mpr hσ2
        have hσ1R : (0 : ℝ) < (σ1 : ℝ) := by exact_mod_cast hσ1pos
        have hσ2R : (0 : ℝ) < (σ2 : ℝ) := by exact_mod_cast hσ2pos
        have hσlt : (σ2 : ℝ) < (σ1 : ℝ) := by exact_mod_cast hlt
        have hrec : 1 / (σ1 : ℝ) < 1 / (σ2 : ℝ) := by
          rw [div_lt_div_iff₀ hσ1R hσ2R]
          linarith
        rw [probWithinOne_eq_of_pos μ2 σ1 hσ1pos,
          probWithinOne_eq_of_pos μ2 σ2 hσ2pos]
        have hcdf := stdN_cdf_strictMono hrec
        linarith
    · rw [heq]
  linarith

end

end awesome_exams.ma212.final.y2019_spring.p1_1
