module

public import awesome_exams.ma101a.midterm.y2024_fall.p6.statement
import Mathlib.Topology.UniformSpace.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2024_fall.p6

open Filter
open scoped Topology

public section

theorem p6 : p6_stmt := by
  intro a f h
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨N, _, hN⟩ := h (η / 2) (by linarith)
    refine ⟨N + 1, ?_⟩
    intro m hm n hn
    rw [Real.dist_eq]
    have hmN : N < m := by omega
    have hnN : N < n := by omega
    have hm' : |a m - f (η / 2)| < η / 2 := hN m hmN
    have hn' : |a n - f (η / 2)| < η / 2 := hN n hnN
    have hsub : a m - a n = (a m - f (η / 2)) - (a n - f (η / 2)) := by ring
    rw [hsub]
    calc |(a m - f (η / 2)) - (a n - f (η / 2))|
        ≤ |a m - f (η / 2)| + |a n - f (η / 2)| := abs_sub _ _
      _ < η / 2 + η / 2 := add_lt_add hm' hn'
      _ = η := by ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨δ / 2, by linarith, ?_⟩
  intro ε hε hdist
  have hεpos : 0 < ε := hε
  have hεlt : ε < δ / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hεpos] at hdist
    exact hdist
  obtain ⟨N, _, hN⟩ := h ε hεpos
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hL (δ / 2) (by linarith)
  let n : ℕ := max (N + 1) M
  have hnN : N < n := by omega
  have hnM : M ≤ n := le_max_right _ _
  have hfa : |a n - f ε| < ε := hN n hnN
  have haL : |a n - L| < δ / 2 := by
    have := hM n hnM
    rwa [Real.dist_eq] at this
  rw [Real.dist_eq]
  have hsplit : f ε - L = (f ε - a n) + (a n - L) := by ring
  rw [hsplit]
  calc |(f ε - a n) + (a n - L)|
      ≤ |f ε - a n| + |a n - L| := abs_add_le _ _
    _ = |a n - f ε| + |a n - L| := by rw [abs_sub_comm]
    _ < ε + δ / 2 := by linarith
    _ < δ := by linarith

end

end awesome_exams.ma101a.midterm.y2024_fall.p6
