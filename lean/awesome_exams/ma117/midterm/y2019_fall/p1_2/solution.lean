module

public import awesome_exams.ma117.midterm.y2019_fall.p1_2.statement

import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p1_2

@[expose] public section

theorem p1_2 : p1_2_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨1, by norm_num, ?_⟩
    intro y hy
    rw [Real.dist_eq] at hy
    rw [abs_lt] at hy
    have hfx : fBad (-1) = -2 := by simp [fBad]
    rw [hfx]
    by_cases hy1 : y = -1
    · subst hy1; simp [fBad]
    · have hy0 : y ≠ 0 := by linarith
      simp only [fBad, hy1, hy0, or_self, ite_false]
      linarith
  · rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨1, by norm_num, ?_⟩
    intro y hy
    rw [Real.dist_eq] at hy
    rw [abs_lt] at hy
    have hfx : fBad (0) = -2 := by simp [fBad]
    rw [hfx]
    by_cases hy0 : y = 0
    · subst hy0; simp [fBad]
    · have hym1 : y ≠ -1 := by linarith
      simp only [fBad, hym1, hy0, or_false, ite_false]
      linarith
  · intro x hx hmax
    rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
    rcases hmax with ⟨ε, hε, hbound⟩
    have hxne1 : x ≠ -1 := ne_of_gt hx.1
    have hxne0 : x ≠ 0 := ne_of_lt hx.2
    have hfx : fBad x = x := by simp [fBad, hxne1, hxne0]
    set δ := min (ε / 2) (-x / 2) with hδdef
    have hδpos : 0 < δ := lt_min (by linarith) (by linarith [hx.2])
    set y := x + δ / 2 with hydef
    have hdist : dist y x < ε := by
      rw [Real.dist_eq, hydef]
      have h1 : δ ≤ ε / 2 := min_le_left _ _
      have heq : x + δ / 2 - x = δ / 2 := by ring
      rw [heq, abs_of_pos (by linarith)]
      linarith
    have hy_gt_x : x < y := by rw [hydef]; linarith
    have hy_lt0 : y < 0 := by
      have h2 : δ ≤ -x / 2 := min_le_right _ _
      rw [hydef]
      linarith [hx.2]
    have hy_ne1 : y ≠ -1 := by linarith [hx.1]
    have hy_ne0 : y ≠ 0 := ne_of_lt hy_lt0
    have hfy : fBad y = y := by simp [fBad, hy_ne1, hy_ne0]
    have hb := hbound hdist
    rw [hfx, hfy] at hb
    linarith

end

end awesome_exams.ma117.midterm.y2019_fall.p1_2
