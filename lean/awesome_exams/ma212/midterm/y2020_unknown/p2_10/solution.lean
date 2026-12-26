module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_10.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_10

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma real_Ioo (u v : ℝ) : volume.real (Set.Ioo u v) = max (v - u) 0 := by
  rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal']

private lemma uniformMeasure210_real_Ioo (a b : ℝ) (hab : a < b) (u v : ℝ) :
    (uniformMeasure210 a b).real (Set.Ioo u v) =
      max (min v b - max u a) 0 / (b - a) := by
  unfold uniformMeasure210
  rw [measureReal_ennreal_smul_apply]
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)]
  rw [measureReal_restrict_apply measurableSet_Ioo]
  rw [Set.Ioo_inter_Ioo, real_Ioo]
  rw [div_eq_mul_inv, mul_comm]

private lemma uniformMeasure210_real_Ioi (a b : ℝ) (hab : a < b) (u : ℝ) :
    (uniformMeasure210 a b).real (Set.Ioi u) =
      max (b - max u a) 0 / (b - a) := by
  unfold uniformMeasure210
  rw [measureReal_ennreal_smul_apply]
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)]
  rw [measureReal_restrict_apply measurableSet_Ioi]
  have hset : Set.Ioi u ∩ Set.Ioo a b = Set.Ioo (max u a) b := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo, max_lt_iff]
    tauto
  rw [hset, real_Ioo]
  rw [div_eq_mul_inv, mul_comm]

theorem p2_10 : p2_10_stmt := by
  intro a b ha hab hP1 hP2
  rw [uniformMeasure210_real_Ioo a b hab 0 3] at hP1
  rw [max_eq_right ha.le] at hP1
  have hminpos : 0 < min 3 b - a := by
    by_contra h
    have hle : min 3 b - a ≤ 0 := not_lt.mp h
    rw [max_eq_right hle, zero_div] at hP1
    norm_num at hP1
  have ha_lt_min : a < min 3 b := by linarith
  have ha3 : a < 3 := lt_of_lt_of_le ha_lt_min (min_le_left 3 b)
  have hb3 : 3 < b := by
    rcases le_or_gt b 3 with hb | hb
    · have hmin : min 3 b = b := min_eq_right hb
      rw [hmin] at hP1
      have hpos : 0 < b - a := sub_pos.mpr hab
      rw [max_eq_left hpos.le, div_self hpos.ne'] at hP1
      norm_num at hP1
    · exact hb
  rw [min_eq_left hb3.le, max_eq_left (sub_pos.mpr ha3).le] at hP1
  rw [uniformMeasure210_real_Ioi a b hab 4] at hP2
  have hmax4 : max (4 : ℝ) a = 4 := max_eq_left (by linarith : a ≤ 4)
  rw [hmax4] at hP2
  have hb4 : 4 < b := by
    by_contra h
    have hle : b - 4 ≤ 0 := by linarith [not_lt.mp h]
    rw [max_eq_right hle, zero_div] at hP2
    norm_num at hP2
  rw [max_eq_left (sub_pos.mpr hb4).le] at hP2
  have hden : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp [hden] at hP1 hP2
  have ha2 : a = 2 := by linarith
  have hb6 : b = 6 := by linarith
  refine ⟨ha2, hb6, ?_⟩
  rw [ha2, hb6, uniformMeasure210_real_Ioo 2 6 (by norm_num) 1 5]
  norm_num

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_10
