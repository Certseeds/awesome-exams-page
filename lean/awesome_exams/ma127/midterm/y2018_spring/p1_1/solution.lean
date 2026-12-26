module

public import awesome_exams.ma127.midterm.y2018_spring.p1_1.statement
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_1

@[expose] public section

private noncomputable def f11 (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then 0 else p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

private lemma f11_slice_x_zero : (fun t : ℝ => f11 (t, 0)) = fun _ => (0 : ℝ) := by
  funext t
  simp [f11]

private lemma f11_slice_y_zero : (fun s : ℝ => f11 (0, s)) = fun _ => (0 : ℝ) := by
  funext s
  simp [f11]

private lemma not_continuousAt_f11 : ¬ ContinuousAt f11 (0, 0) := by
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
  have hft : f11 (t, t) = 1 / 2 := by
    have hne : (t, t) ≠ ((0 : ℝ), (0 : ℝ)) := by
      intro h
      exact htne (congrArg Prod.fst h)
    have hden : t ^ 2 + t ^ 2 ≠ 0 := by positivity
    simp only [f11]
    rw [ite_eq_right hne]
    field_simp [hden]
    ring
  have hf0 : f11 ((0 : ℝ), (0 : ℝ)) = 0 := by simp [f11]
  rw [hft, hf0, Real.dist_eq] at hclose
  norm_num at hclose

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt
  intro h
  have hx : DifferentiableAt ℝ (fun t : ℝ => f11 (t, 0)) 0 := by
    rw [f11_slice_x_zero]
    exact differentiableAt_const (c := (0 : ℝ))
  have hy : DifferentiableAt ℝ (fun s : ℝ => f11 (0, s)) 0 := by
    rw [f11_slice_y_zero]
    exact differentiableAt_const (c := (0 : ℝ))
  exact not_continuousAt_f11 (h f11 0 0 hx hy)

end

end awesome_exams.ma127.midterm.y2018_spring.p1_1
