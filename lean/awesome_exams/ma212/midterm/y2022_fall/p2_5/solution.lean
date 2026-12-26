module

public import awesome_exams.ma212.midterm.y2022_fall.p2_5.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_5

open MeasureTheory

@[expose] public section

private lemma volume_inter_piece (b : ℝ) :
    volume.real ((Set.Ioo (1 : ℝ) 3) ∩ Set.Ioo (0 : ℝ) b) =
      if b ≤ 1 then 0 else if b ≤ 3 then b - 1 else 2 := by
  by_cases h1 : b ≤ 1
  · have hset : (Set.Ioo (1 : ℝ) 3) ∩ Set.Ioo (0 : ℝ) b = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
      intro h
      linarith [h.1.1, h.2.2]
    rw [hset, measureReal_empty, if_pos h1]
  · have hb1 : 1 < b := lt_of_not_ge h1
    by_cases h3 : b ≤ 3
    · have hset : (Set.Ioo (1 : ℝ) 3) ∩ Set.Ioo (0 : ℝ) b = Set.Ioo (1 : ℝ) b := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioo]
        constructor
        · rintro ⟨⟨hx1, _⟩, ⟨_, hxb⟩⟩
          exact ⟨hx1, hxb⟩
        · rintro ⟨hx1, hxb⟩
          exact ⟨⟨hx1, lt_of_lt_of_le hxb h3⟩, ⟨by linarith, hxb⟩⟩
      rw [hset, if_neg h1, if_pos h3, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ b - 1)]
    · have hb3 : 3 < b := lt_of_not_ge h3
      have hset : (Set.Ioo (1 : ℝ) 3) ∩ Set.Ioo (0 : ℝ) b = Set.Ioo (1 : ℝ) 3 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioo]
        constructor
        · rintro ⟨h, _⟩
          exact h
        · intro h
          exact ⟨h, ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      rw [hset, if_neg h1, if_neg h3, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 - 1)]
      norm_num

private lemma uniformMeasure25_prob (b : ℝ) (hb : 0 < b) :
    IsProbabilityMeasure (uniformMeasure25 b) := by
  rw [isProbabilityMeasure_iff_real]
  unfold uniformMeasure25
  rw [measureReal_ennreal_smul_apply, measureReal_restrict_apply_univ]
  simp only [measureReal_def, Real.volume_Ioo, sub_zero]
  rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / b),
    ENNReal.toReal_ofReal (le_of_lt hb)]
  field_simp [ne_of_gt hb]

private lemma uniformMeasure25_Ioo13 (b : ℝ) (hb : 0 < b) :
    (uniformMeasure25 b).real (Set.Ioo (1 : ℝ) 3) =
      if b ≤ 1 then 0 else if b ≤ 3 then (b - 1) / b else 2 / b := by
  unfold uniformMeasure25
  rw [measureReal_ennreal_smul_apply, measureReal_restrict_apply measurableSet_Ioo,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / b),
    volume_inter_piece b]
  split_ifs with h1 h3
  · ring
  · field_simp [ne_of_gt hb]
  · field_simp [ne_of_gt hb]

private lemma uniformMeasure25_Ioo13_iff (b : ℝ) (hb : 0 < b) :
    ((uniformMeasure25 b).real (Set.Ioo (1 : ℝ) 3) = 1 / 3 ↔
      b = 6 ∨ b = 3 / 2) := by
  rw [uniformMeasure25_Ioo13 b hb]
  by_cases h1 : b ≤ 1
  · rw [if_pos h1]
    constructor
    · intro h
      norm_num at h
    · rintro (h | h) <;> linarith
  · have hb1 : 1 < b := lt_of_not_ge h1
    by_cases h3 : b ≤ 3
    · rw [if_neg h1, if_pos h3]
      constructor
      · intro h
        field_simp [ne_of_gt hb] at h
        right
        linarith
      · rintro (h | h)
        · linarith
        · rw [h]
          norm_num
    · have hb3 : 3 < b := lt_of_not_ge h3
      rw [if_neg h1, if_neg h3]
      constructor
      · intro h
        field_simp [ne_of_gt hb] at h
        left
        linarith
      · rintro (h | h)
        · rw [h]
          norm_num
        · linarith

theorem p2_5 : p2_5_stmt := by
  intro b hb
  have hiff := uniformMeasure25_Ioo13_iff b hb
  refine ⟨uniformMeasure25_prob b hb, hiff, ?_⟩
  constructor
  · rintro ⟨hb3, hprob⟩
    rcases hiff.mp hprob with h6 | h32
    · exact h6
    · linarith
  · intro h6
    refine ⟨?_, hiff.mpr (Or.inl h6)⟩
    rw [h6]
    norm_num

end

end awesome_exams.ma212.midterm.y2022_fall.p2_5
