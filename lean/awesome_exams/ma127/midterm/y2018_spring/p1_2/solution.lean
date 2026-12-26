module

public import awesome_exams.ma127.midterm.y2018_spring.p1_2.statement
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_2

@[expose] public section

private lemma not_continuousAt_f12 : ¬ ContinuousAt f12 (0, 0) := by
  intro hc
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδpos, hδ⟩ := hc (1 / 2) (by norm_num)
  set t : ℝ := δ / 3 with ht_def
  have htpos : 0 < t := by positivity
  have htne : t ≠ 0 := htpos.ne'
  have hdist : dist ((t, t) : ℝ × ℝ) ((0, 0) : ℝ × ℝ) < δ := by
    rw [Prod.dist_eq]
    have h1 : dist t (0 : ℝ) = t := by
      rw [Real.dist_eq]
      simp [abs_of_pos htpos]
    rw [h1, max_self]
    linarith
  have hclose := hδ (x := ((t, t) : ℝ × ℝ)) hdist
  have hft : f12 (t, t) = 1 / 2 := by
    have hne : (t, t) ≠ ((0 : ℝ), (0 : ℝ)) := by
      intro h
      exact htne (congrArg Prod.fst h)
    have hden : t ^ 2 + t ^ 2 ≠ 0 := by positivity
    simp only [f12]
    rw [ite_eq_right hne]
    field_simp [hden]
    ring
  have hf0 : f12 ((0 : ℝ), (0 : ℝ)) = 0 := by simp [f12]
  rw [hft, hf0, Real.dist_eq] at hclose
  norm_num at hclose

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt
  exact not_continuousAt_f12

end

end awesome_exams.ma127.midterm.y2018_spring.p1_2
