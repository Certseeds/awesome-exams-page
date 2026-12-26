module

public import awesome_exams.ma212.midterm.y2021_spring.p3_2.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_2

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma unif01 : unifOpen32 (0 : ℝ) 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  unfold unifOpen32
  norm_num

private lemma unif02 : unifOpen32 (0 : ℝ) 2 =
    ENNReal.ofReal (1 / 2) • volume.restrict (Set.Ioo (0 : ℝ) 2) := by
  unfold unifOpen32
  norm_num

private lemma yLaw32_eq :
    yLaw32 = ENNReal.ofReal (1 / 2) • volume.restrict (Set.Ioo (0 : ℝ) 1) +
      ENNReal.ofReal (1 / 4) • volume.restrict (Set.Ioo (0 : ℝ) 2) := by
  unfold yLaw32
  rw [unif01, unif02, smul_smul]
  congr 1
  have hc : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) =
      ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [hc]

private lemma pdfY32_rep (y : ℝ) :
    ENNReal.ofReal (pdfY32 y) =
      (Set.Ico (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (3 / 4)) y +
      (Set.Ico (1 : ℝ) 2).indicator (fun _ => ENNReal.ofReal (1 / 4)) y := by
  unfold pdfY32
  by_cases h1 : 0 ≤ y ∧ y < 1
  · have hy1 : y ∈ Set.Ico (0 : ℝ) 1 := h1
    have hy2 : y ∉ Set.Ico (1 : ℝ) 2 := by
      intro hy
      rw [Set.mem_Ico] at hy
      linarith [h1.2, hy.1]
    simp [h1, hy1, hy2]
  · by_cases h2 : 1 ≤ y ∧ y < 2
    · have hy1 : y ∉ Set.Ico (0 : ℝ) 1 := by
        intro hy
        rw [Set.mem_Ico] at hy
        linarith [h2.1, hy.2]
      have hy2 : y ∈ Set.Ico (1 : ℝ) 2 := h2
      simp [h1, h2, hy1, hy2]
    · have hy1 : y ∉ Set.Ico (0 : ℝ) 1 := by
        intro hy
        rw [Set.mem_Ico] at hy
        exact h1 hy
      have hy2 : y ∉ Set.Ico (1 : ℝ) 2 := by
        intro hy
        rw [Set.mem_Ico] at hy
        exact h2 hy
      simp [h1, h2, hy1, hy2]

private lemma density_eq_Ico :
    volume.withDensity (fun y : ℝ => ENNReal.ofReal (pdfY32 y)) =
      ENNReal.ofReal (3 / 4) • volume.restrict (Set.Ico (0 : ℝ) 1) +
      ENNReal.ofReal (1 / 4) • volume.restrict (Set.Ico (1 : ℝ) 2) := by
  rw [show (fun y : ℝ => ENNReal.ofReal (pdfY32 y)) =
      (fun y => (Set.Ico (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (3 / 4)) y +
        (Set.Ico (1 : ℝ) 2).indicator (fun _ => ENNReal.ofReal (1 / 4)) y) from
    funext pdfY32_rep]
  change volume.withDensity ((fun y : ℝ => (Set.Ico (0 : ℝ) 1).indicator
      (fun _ => ENNReal.ofReal (3 / 4)) y) +
      (fun y : ℝ => (Set.Ico (1 : ℝ) 2).indicator
        (fun _ => ENNReal.ofReal (1 / 4)) y)) = _
  rw [withDensity_add_left (measurable_const.indicator measurableSet_Ico)]
  rw [withDensity_indicator measurableSet_Ico (fun _ : ℝ => ENNReal.ofReal (3 / 4)),
    withDensity_indicator measurableSet_Ico (fun _ : ℝ => ENNReal.ofReal (1 / 4)),
    withDensity_const, withDensity_const]

private lemma restrict_Ioo02_eq :
    volume.restrict (Set.Ioo (0 : ℝ) 2) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) + volume.restrict (Set.Ioo (1 : ℝ) 2) := by
  have hIco_union : Set.Ico (0 : ℝ) 2 = Set.Ico (0 : ℝ) 1 ∪ Set.Ico (1 : ℝ) 2 := by
    ext x
    simp only [Set.mem_Ico, Set.mem_union]
    constructor
    · rintro ⟨h0, h2⟩
      by_cases h1 : x < 1
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨le_of_not_gt h1, h2⟩
    · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩)
      · exact ⟨h0, lt_trans h1 (by norm_num)⟩
      · exact ⟨le_trans (by norm_num) h1, h2⟩
  have hdisj : Disjoint (Set.Ico (0 : ℝ) 1) (Set.Ico (1 : ℝ) 2) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2, h2.1]
  rw [restrict_Ioo_eq_restrict_Ico (μ := volume) (a := (0 : ℝ)) (b := 2),
    hIco_union, Measure.restrict_union hdisj measurableSet_Ico,
    ← restrict_Ioo_eq_restrict_Ico (μ := volume) (a := (0 : ℝ)) (b := 1),
    ← restrict_Ioo_eq_restrict_Ico (μ := volume) (a := (1 : ℝ)) (b := 2)]

private lemma yLaw32_eq_Ioo :
    yLaw32 = ENNReal.ofReal (3 / 4) • volume.restrict (Set.Ioo (0 : ℝ) 1) +
      ENNReal.ofReal (1 / 4) • volume.restrict (Set.Ioo (1 : ℝ) 2) := by
  rw [yLaw32_eq, restrict_Ioo02_eq, smul_add]
  have hcoeff : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) =
      ENNReal.ofReal (3 / 4) := by
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  rw [← add_assoc, ← add_smul, hcoeff]

private lemma yLaw32_eq_density :
    yLaw32 = volume.withDensity (fun y : ℝ => ENNReal.ofReal (pdfY32 y)) := by
  rw [yLaw32_eq_Ioo, density_eq_Ico]
  rw [← restrict_Ioo_eq_restrict_Ico (μ := volume) (a := (0 : ℝ)) (b := 1),
    ← restrict_Ioo_eq_restrict_Ico (μ := volume) (a := (1 : ℝ)) (b := 2)]

private lemma volume_Ioo_ne_top (a b : ℝ) : volume (Set.Ioo a b) ≠ ∞ := by
  rw [Real.volume_Ioo]
  simp

private lemma yLaw32_real_apply {S : Set ℝ} (hS : MeasurableSet S) :
    yLaw32.real S =
      (1 / 2) * volume.real (S ∩ Set.Ioo (0 : ℝ) 1) +
        (1 / 4) * volume.real (S ∩ Set.Ioo (0 : ℝ) 2) := by
  have hfin1 : (ENNReal.ofReal (1 / 2) • volume.restrict (Set.Ioo (0 : ℝ) 1)) S ≠ ∞ := by
    rw [smul_apply, smul_eq_mul]
    refine ENNReal.mul_ne_top (by simp) ?_
    have hle : (volume.restrict (Set.Ioo (0 : ℝ) 1)) S ≤
        volume (Set.Ioo (0 : ℝ) 1) := by
      calc
        _ ≤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) Set.univ :=
          measure_mono (Set.subset_univ S)
        _ = volume (Set.Ioo (0 : ℝ) 1) := Measure.restrict_apply_univ _
    exact ne_top_of_le_ne_top (volume_Ioo_ne_top 0 1) hle
  have hfin2 : (ENNReal.ofReal (1 / 4) • volume.restrict (Set.Ioo (0 : ℝ) 2)) S ≠ ∞ := by
    rw [smul_apply, smul_eq_mul]
    refine ENNReal.mul_ne_top (by simp) ?_
    have hle : (volume.restrict (Set.Ioo (0 : ℝ) 2)) S ≤
        volume (Set.Ioo (0 : ℝ) 2) := by
      calc
        _ ≤ (volume.restrict (Set.Ioo (0 : ℝ) 2)) Set.univ :=
          measure_mono (Set.subset_univ S)
        _ = volume (Set.Ioo (0 : ℝ) 2) := Measure.restrict_apply_univ _
    exact ne_top_of_le_ne_top (volume_Ioo_ne_top 0 2) hle
  rw [yLaw32_eq, measureReal_add_apply hfin1 hfin2, measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, measureReal_restrict_apply hS,
    measureReal_restrict_apply hS]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]

private lemma yLaw32_prob : IsProbabilityMeasure yLaw32 := by
  rw [isProbabilityMeasure_iff_real]
  have h := yLaw32_real_apply (S := Set.univ) MeasurableSet.univ
  simp only [Set.univ_inter] at h
  rw [h, Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1),
    Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem p3_2 : p3_2_stmt := by
  refine ⟨yLaw32_prob, ?_, yLaw32_eq_density⟩
  intro y
  have hreal := yLaw32_real_apply (S := Set.Iic y) measurableSet_Iic
  rw [hreal]
  unfold cdfY32
  by_cases hy0 : y < 0
  · have h1 : Set.Iic y ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hx, h0, _⟩
        linarith
      · intro h
        exact False.elim h
    have h2 : Set.Iic y ∩ Set.Ioo (0 : ℝ) 2 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hx, h0, _⟩
        linarith
      · intro h
        exact False.elim h
    rw [h1, h2, ite_eq_left hy0]
    norm_num
  · by_cases hy1 : y < 1
    · have hy0le : (0 : ℝ) ≤ y := le_of_not_gt hy0
      have h1 : Set.Iic y ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) y := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        constructor
        · rintro ⟨hx, h0, _⟩
          exact ⟨h0, hx⟩
        · rintro ⟨h0, hx⟩
          exact ⟨hx, h0, lt_of_le_of_lt hx hy1⟩
      have h2 : Set.Iic y ∩ Set.Ioo (0 : ℝ) 2 = Set.Ioc (0 : ℝ) y := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        constructor
        · rintro ⟨hx, h0, _⟩
          exact ⟨h0, hx⟩
        · rintro ⟨h0, hx⟩
          exact ⟨hx, h0, by linarith⟩
      rw [h1, h2, Real.volume_real_Ioc_of_le hy0le]
      rw [ite_eq_right hy0, ite_eq_left hy1]
      ring
    · by_cases hy2 : y < 2
      · have hy1le : (1 : ℝ) ≤ y := le_of_not_gt hy1
        have h1 : Set.Iic y ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo]
          constructor
          · rintro ⟨_, h0, h1⟩
            exact ⟨h0, h1⟩
          · rintro ⟨h0, h1⟩
            exact ⟨le_trans (le_of_lt h1) hy1le, h0, h1⟩
        have h2 : Set.Iic y ∩ Set.Ioo (0 : ℝ) 2 = Set.Ioc (0 : ℝ) y := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
          constructor
          · rintro ⟨hx, h0, _⟩
            exact ⟨h0, hx⟩
          · rintro ⟨h0, hx⟩
            exact ⟨hx, h0, by linarith⟩
        rw [h1, h2, Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1),
          Real.volume_real_Ioc_of_le (by linarith : (0 : ℝ) ≤ y)]
        rw [ite_eq_right hy0, ite_eq_right hy1, ite_eq_left hy2]
        ring
      · have hy1le : (1 : ℝ) ≤ y := le_of_not_gt hy1
        have hy2le : (2 : ℝ) ≤ y := le_of_not_gt hy2
        have h1 : Set.Iic y ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo]
          constructor
          · rintro ⟨_, h0, h1⟩
            exact ⟨h0, h1⟩
          · rintro ⟨h0, h1⟩
            exact ⟨le_trans (le_of_lt h1) hy1le, h0, h1⟩
        have h2 : Set.Iic y ∩ Set.Ioo (0 : ℝ) 2 = Set.Ioo (0 : ℝ) 2 := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo]
          constructor
          · rintro ⟨_, h0, h1⟩
            exact ⟨h0, h1⟩
          · rintro ⟨h0, h1⟩
            exact ⟨le_trans (le_of_lt h1) hy2le, h0, h1⟩
        rw [h1, h2, Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1),
          Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 2)]
        rw [ite_eq_right hy0, ite_eq_right hy1, ite_eq_right hy2]
        norm_num

end

end awesome_exams.ma212.midterm.y2021_spring.p3_2
