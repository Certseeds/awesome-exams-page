module

public import awesome_exams.ma101a.final.y2020_fall.p1_3.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2020_fall.p1_3

open MeasureTheory Filter Set
open scoped Topology

public section

private lemma dirichlet_rat {x : ℝ} (hx : x ∈ Set.range ((↑) : ℚ → ℝ)) :
    dirichlet x = 1 := by
  simp [dirichlet, hx]

private lemma dirichlet_irr {x : ℝ} (hx : x ∉ Set.range ((↑) : ℚ → ℝ)) :
    dirichlet x = 0 := by
  simp [dirichlet, hx]

private lemma dirichlet_not_continuousAt (x : ℝ) : ¬ ContinuousAt dirichlet x := by
  intro hc
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδpos, hδ⟩ := hc (1 / 2) (by norm_num)
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · obtain ⟨r, hr, hx1, hx2⟩ :=
      exists_irrational_btwn (show x - δ / 2 < x + δ / 2 by linarith)
    have hr_mem : r ∉ Set.range ((↑) : ℚ → ℝ) := hr
    have hdist : dist r x < δ := by
      rw [Real.dist_eq]
      have : |r - x| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    have hball := hδ hdist
    rw [dirichlet_irr hr_mem, dirichlet_rat hx] at hball
    norm_num [Real.dist_eq] at hball
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - δ / 2 < x + δ / 2 by linarith)
    have hq_mem : (q : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨q, rfl⟩
    have hdist : dist (q : ℝ) x < δ := by
      rw [Real.dist_eq]
      have : |(q : ℝ) - x| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    have hball := hδ hdist
    rw [dirichlet_rat hq_mem, dirichlet_irr hx] at hball
    norm_num [Real.dist_eq] at hball

/-- 第 1-3 题（判断题，结论为假）：取 $[0,1]$ 上的 Dirichlet 函数为反例。 -/
theorem p1_3 : p1_3_stmt := by
  intro H
  have hbdd : BoundedOnInterval dirichlet (Set.Icc (0 : ℝ) 1) := by
    refine ⟨1, ?_⟩
    intro x _
    by_cases h : x ∈ Set.range ((↑) : ℚ → ℝ)
    · rw [dirichlet_rat h]
      norm_num
    · rw [dirichlet_irr h]
      norm_num
  have hae := (H 0 1 dirichlet hbdd).2
  rw [MeasureTheory.ae_iff] at hae
  have hset : {x : ℝ | ¬ ContinuousAt dirichlet x} = Set.univ := by
    ext x
    simp [dirichlet_not_continuousAt x]
  rw [hset, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc] at hae
  norm_num at hae

end

end awesome_exams.ma101a.final.y2020_fall.p1_3
