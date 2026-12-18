module

public import awesome_exams.ma101a.midterm.y2024_fall.p5.statement
import Mathlib.Algebra.Order.Star.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2024_fall.p5

open Filter
open scoped Topology

public section

theorem p5 : p5_stmt := by
  intro I f _ hf hlt
  rw [Metric.uniformContinuousOn_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hf ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  have hfx : 1 < |f x| := hlt x hx
  have hfy : 1 < |f y| := hlt y hy
  have hfx0 : f x ≠ 0 := by
    apply abs_pos.mp
    linarith
  have hfy0 : f y ≠ 0 := by
    apply abs_pos.mp
    linarith
  have hdist_f : |f x - f y| < ε := by
    have h := hball x hx y hy hxy
    rwa [Real.dist_eq] at h
  have hinv : 1 / f x - 1 / f y = (f y - f x) / (f x * f y) := by
    rw [one_div, one_div, inv_sub_inv hfx0 hfy0]
  have hmul : 1 < |f x| * |f y| := by
    nlinarith [abs_nonneg (f x), abs_nonneg (f y)]
  have hbound : |1 / f x - 1 / f y| ≤ |f x - f y| := by
    rw [hinv, abs_div, abs_mul, abs_sub_comm (f y) (f x)]
    exact div_le_self (abs_nonneg _) (le_of_lt hmul)
  rw [Real.dist_eq]
  linarith

end

end awesome_exams.ma101a.midterm.y2024_fall.p5
