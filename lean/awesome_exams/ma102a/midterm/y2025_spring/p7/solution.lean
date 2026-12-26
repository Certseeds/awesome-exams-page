module

public import awesome_exams.ma102a.midterm.y2025_spring.p7.statement
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p7

open Metric Filter
open scoped Topology

public section

set_option linter.dupNamespace false in
theorem p7 : p7_stmt := by
  intro n hn E hden
  apply Set.eq_univ_of_forall
  intro x
  change AccPt x (Filter.principal E)
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let i0 : Fin n := ⟨0, hn⟩
  let b : Fin n → ℝ := Function.update x i0 (x i0 + r / 4)
  have hbi : b i0 = x i0 + r / 4 := Function.update_self _ _ _
  have hlow : r / 4 ≤ dist b x := by
    have hle : dist (b i0) (x i0) ≤ dist b x := dist_le_pi_dist b x i0
    rw [hbi, Real.dist_eq] at hle
    have habs : x i0 + r / 4 - x i0 = r / 4 := by ring
    rw [habs, abs_of_pos (by linarith)] at hle
    exact hle
  have hup : dist b x < r / 2 := by
    rw [dist_pi_lt_iff (by linarith : (0 : ℝ) < r / 2)]
    intro i
    by_cases hi : i = i0
    · subst hi
      rw [hbi, Real.dist_eq]
      have habs : x i0 + r / 4 - x i0 = r / 4 := by ring
      rw [habs, abs_of_pos (by linarith)]
      linarith
    · have hb : b i = x i := Function.update_of_ne hi _ _
      rw [hb, dist_self]
      linarith
  have hxnot : x ∉ Metric.ball b (r / 8) := by
    intro hx
    rw [Metric.mem_ball, dist_comm] at hx
    linarith
  obtain ⟨w, hw⟩ := hden b (r / 8) (by positivity)
  have hwb : dist w b < r / 8 := Metric.mem_ball.mp hw.1
  have hwx : dist w x < r := by
    have htri := dist_triangle w b x
    linarith
  refine ⟨w, ⟨?_, hw.2⟩, ?_⟩
  · exact hball (Metric.mem_ball.mpr hwx)
  · intro hweq
    exact hxnot (hweq ▸ hw.1)

end

end awesome_exams.ma102a.midterm.y2025_spring.p7
