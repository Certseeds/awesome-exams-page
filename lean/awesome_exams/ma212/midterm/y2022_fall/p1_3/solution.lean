module

public import awesome_exams.ma212.midterm.y2022_fall.p1_3.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_3

open MeasureTheory Filter
open scoped ENNReal

@[expose] public section

private lemma measure13_prob : IsProbabilityMeasure measure13 := by
  rw [isProbabilityMeasure_iff_real]
  unfold measure13
  rw [measureReal_restrict_apply_univ]
  have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / 2)) (Set.Icc (1 : ℝ) (3 / 2)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Icc] at h1 h2
    linarith
  rw [measureReal_union hdisj measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)]
  simp only [measureReal_def, Real.volume_Icc]
  norm_num

private lemma volume_Iic_inter_Icc_real (a b x : ℝ) (hab : a ≤ b) :
    volume.real (Set.Iic x ∩ Set.Icc a b) = min (max (x - a) 0) (b - a) := by
  by_cases hxa : x < a
  · have hset : Set.Iic x ∩ Set.Icc a b = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      intro h
      linarith [h.1, h.2.1]
    rw [hset, measureReal_empty]
    have h1 : x - a < 0 := by linarith
    have h2 : 0 ≤ b - a := by linarith
    rw [max_eq_right (le_of_lt h1), min_eq_left h2]
  · have hxa' : a ≤ x := le_of_not_gt hxa
    by_cases hxb : x < b
    · have hset : Set.Iic x ∩ Set.Icc a b = Set.Icc a x := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨hyx, hya, _⟩
          exact ⟨hya, hyx⟩
        · rintro ⟨hya, hyx⟩
          exact ⟨hyx, hya, by linarith⟩
      rw [hset, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ x - a)]
      have h1 : 0 ≤ x - a := by linarith
      have h2 : x - a ≤ b - a := by linarith
      rw [max_eq_left h1, min_eq_left h2]
    · have hxb' : b ≤ x := le_of_not_gt hxb
      have hset : Set.Iic x ∩ Set.Icc a b = Set.Icc a b := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨_, h⟩
          exact h
        · rintro ⟨hya, hyb⟩
          exact ⟨le_trans hyb hxb', hya, hyb⟩
      rw [hset, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ b - a)]
      have h1 : 0 ≤ x - a := by linarith
      have h2 : b - a ≤ x - a := by linarith
      rw [max_eq_left h1, min_eq_right h2]

private lemma measure13_real_Iic (x : ℝ) :
    measure13.real (Set.Iic x) =
      min (max x 0) (1 / 2) + min (max (x - 1) 0) (1 / 2) := by
  unfold measure13
  rw [measureReal_restrict_apply measurableSet_Iic]
  have hset : Set.Iic x ∩ (Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2)) =
      (Set.Iic x ∩ Set.Icc (0 : ℝ) (1 / 2)) ∪
        (Set.Iic x ∩ Set.Icc (1 : ℝ) (3 / 2)) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  rw [hset]
  have hdisj : Disjoint (Set.Iic x ∩ Set.Icc (0 : ℝ) (1 / 2))
      (Set.Iic x ∩ Set.Icc (1 : ℝ) (3 / 2)) := by
    rw [Set.disjoint_left]
    intro y h1 h2
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc] at h1 h2
    linarith [h1.2.2, h2.2.1]
  have hfin1 : volume (Set.Iic x ∩ Set.Icc (0 : ℝ) (1 / 2)) ≠ ∞ := by
    have htop : volume (Set.Icc (0 : ℝ) (1 / 2)) ≠ ∞ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htop (measure_mono Set.inter_subset_right)
  have hfin2 : volume (Set.Iic x ∩ Set.Icc (1 : ℝ) (3 / 2)) ≠ ∞ := by
    have htop : volume (Set.Icc (1 : ℝ) (3 / 2)) ≠ ∞ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htop (measure_mono Set.inter_subset_right)
  rw [measureReal_union hdisj (measurableSet_Iic.inter measurableSet_Icc) hfin1 hfin2]
  rw [volume_Iic_inter_Icc_real 0 (1 / 2) x (by norm_num),
    volume_Iic_inter_Icc_real 1 (3 / 2) x (by norm_num)]
  norm_num

private lemma cdf13_eq_clamp (x : ℝ) :
    cdf13 x = min (max x 0) (1 / 2) + min (max (x - 1) 0) (1 / 2) := by
  by_cases h0 : x < 0
  · have hx : x ≤ 0 := le_of_lt h0
    have hx1 : x - 1 ≤ 0 := by linarith
    unfold cdf13
    rw [if_pos h0, max_eq_right hx, max_eq_right hx1]
    simp
  · have hx0 : 0 ≤ x := le_of_not_gt h0
    by_cases h1 : x < 1 / 2
    · have hx1 : x ≤ 1 := by linarith
      have hxm : x - 1 ≤ 0 := by linarith
      unfold cdf13
      rw [if_neg h0, if_pos h1, max_eq_left hx0, min_eq_left (le_of_lt h1),
        max_eq_right hxm]
      simp
    · have hx1 : 1 / 2 ≤ x := le_of_not_gt h1
      by_cases h2 : x < 1
      · have hxm : x - 1 ≤ 0 := by linarith
        unfold cdf13
        rw [if_neg h0, if_neg h1, if_pos h2, max_eq_left hx0, min_eq_right hx1,
          max_eq_right hxm]
        simp
      · have hx2 : 1 ≤ x := le_of_not_gt h2
        have hxm0 : 0 ≤ x - 1 := by linarith
        by_cases h3 : x < 3 / 2
        · have hxm1 : x - 1 ≤ 1 / 2 := by linarith
          unfold cdf13
          rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3, max_eq_left hx0,
            min_eq_right hx1, max_eq_left hxm0, min_eq_left hxm1]
          ring
        · have hx3 : 3 / 2 ≤ x := le_of_not_gt h3
          have hxm1 : 1 / 2 ≤ x - 1 := by linarith
          unfold cdf13
          rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, max_eq_left hx0,
            min_eq_right hx1, max_eq_left hxm0, min_eq_right hxm1]
          norm_num

private lemma cdf13_isCDF : IsCDF13 cdf13 := by
  rw [show cdf13 = fun x : ℝ => min (max x 0) (1 / 2) + min (max (x - 1) 0) (1 / 2) from
    funext cdf13_eq_clamp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact add_le_add
      (min_le_min (max_le_max hxy le_rfl) le_rfl)
      (min_le_min (max_le_max (by linarith) le_rfl) le_rfl)
  · have h1 : Continuous (fun x : ℝ => min (max x 0) (1 / 2)) :=
      Continuous.min (Continuous.max continuous_id continuous_const) continuous_const
    have h2 : Continuous (fun x : ℝ => min (max (x - 1) 0) (1 / 2)) :=
      Continuous.min (Continuous.max (continuous_id.sub continuous_const) continuous_const)
        continuous_const
    exact h1.add h2
  · refine Filter.Tendsto.congr' ?_
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (nhds (0 : ℝ)))
    filter_upwards [Iic_mem_atBot (0 : ℝ)] with x hx
    have hx' : x ≤ 0 := hx
    have hxm : x - 1 ≤ 0 := by linarith
    rw [max_eq_right hx', max_eq_right hxm]
    simp
  · refine Filter.Tendsto.congr' ?_
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds (1 : ℝ)))
    filter_upwards [Ici_mem_atTop (3 / 2 : ℝ)] with x hx
    have hx' : (3 / 2 : ℝ) ≤ x := hx
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hx1 : (1 / 2 : ℝ) ≤ x := by linarith
    have hxm0 : (0 : ℝ) ≤ x - 1 := by linarith
    have hxm1 : (1 / 2 : ℝ) ≤ x - 1 := by linarith
    rw [max_eq_left hx0, min_eq_right hx1, max_eq_left hxm0, min_eq_right hxm1]
    norm_num

theorem p1_3 : p1_3_stmt := by
  refine ⟨measure13_prob, ?_, cdf13_isCDF⟩
  intro x
  rw [measure13_real_Iic x, ← cdf13_eq_clamp x]

end

end awesome_exams.ma212.midterm.y2022_fall.p1_3
