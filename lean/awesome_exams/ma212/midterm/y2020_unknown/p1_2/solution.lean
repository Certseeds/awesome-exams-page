module

public import awesome_exams.ma212.midterm.y2020_unknown.p1_2.statement
import Aesop.Main
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Dirac.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_2

open MeasureTheory Filter
open scoped Topology

@[expose] public section

theorem p1_2 : p1_2_stmt := by
  constructor
  · unfold delta00_12
    infer_instance
  · intro h
    have hzero : (fun x : ℝ => cdf12 delta00_12 x (-1)) = fun _ => (0 : ℝ) := by
      funext x
      unfold cdf12 delta00_12
      have hnotmem : ¬ ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ≤ x ∧ p.2 ≤ (-1 : ℝ)} := by
        simp
      have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ x ∧ p.2 ≤ (-1 : ℝ)} := by
        measurability
      simp [Measure.real, Measure.dirac_apply' _ hmeas, hnotmem]
    rw [hzero] at h
    have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds
    have heq : (1 : ℝ) = 0 := tendsto_nhds_unique h h0
    norm_num at heq

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_2
