module

public import awesome_exams.ma127.final.y2024_spring.p1_1.statement

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p1_1

open Filter
open scoped Topology

public section

private noncomputable def f11 (p : ℝ × ℝ) : ℝ :=
  if p = ((0 : ℝ), (0 : ℝ)) then 0 else p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

private noncomputable def v11 : ℝ × ℝ :=
  (1 / Real.sqrt 2, 1 / Real.sqrt 2)

private noncomputable def g11 (t : ℝ) : ℝ :=
  f11 (t * (1 / Real.sqrt 2), t * (1 / Real.sqrt 2))

private lemma f11_axis_x (x : ℝ) : f11 (x, 0) = 0 := by
  unfold f11
  by_cases hx : x = 0
  · subst hx
    simp
  · have hpne : (x, (0 : ℝ)) ≠ ((0 : ℝ), (0 : ℝ)) := by
      intro h
      apply hx
      simpa using congrArg Prod.fst h
    simp [hpne]

private lemma f11_axis_y (y : ℝ) : f11 (0, y) = 0 := by
  unfold f11
  by_cases hy : y = 0
  · subst hy
    simp
  · have hpne : ((0 : ℝ), y) ≠ ((0 : ℝ), (0 : ℝ)) := by
      intro h
      apply hy
      simpa using congrArg Prod.snd h
    simp [hpne]

private lemma f11_diag (t : ℝ) (ht : t ≠ 0) : f11 (t, t) = 1 / 2 := by
  unfold f11
  have hpne : (t, t) ≠ ((0 : ℝ), (0 : ℝ)) := by
    intro h
    apply ht
    simpa using congrArg Prod.fst h
  simp only [hpne, ite_false]
  have hden : t ^ 2 + t ^ 2 ≠ 0 := by
    have := sq_pos_of_ne_zero ht
    nlinarith
  field_simp [hden]
  ring

private lemma partialX_f11 : partialXExists f11 ((0 : ℝ), (0 : ℝ)) := by
  unfold partialXExists
  have hfun : (fun x : ℝ => f11 (x, ((0 : ℝ), (0 : ℝ)).2)) = fun _ : ℝ => (0 : ℝ) := by
    funext x
    simpa using f11_axis_x x
  rw [hfun]
  exact differentiableAt_const 0

private lemma partialY_f11 : partialYExists f11 ((0 : ℝ), (0 : ℝ)) := by
  unfold partialYExists
  have hfun : (fun y : ℝ => f11 (((0 : ℝ), (0 : ℝ)).1, y)) = fun _ : ℝ => (0 : ℝ) := by
    funext y
    simpa using f11_axis_y y
  rw [hfun]
  exact differentiableAt_const 0

private lemma not_continuousAt_f11 : ¬ ContinuousAt f11 ((0 : ℝ), (0 : ℝ)) := by
  intro hcont
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (1 / 4) (by norm_num)
  let t : ℝ := min (δ / 2) (1 / 2)
  have htpos : 0 < t := lt_min (by linarith) (by norm_num)
  have htδ : t < δ := by
    have h1 : t ≤ δ / 2 := min_le_left _ _
    linarith
  have htne : t ≠ 0 := htpos.ne'
  let q : ℝ × ℝ := (t, t)
  have hdistq : dist q ((0 : ℝ), (0 : ℝ)) < δ := by
    rw [Prod.dist_eq]
    apply max_lt
    · have h1 : dist q.1 (0 : ℝ) = |t| := by simp [q]
      rw [h1, abs_of_pos htpos]
      linarith
    · have h1 : dist q.2 (0 : ℝ) = |t| := by simp [q]
      rw [h1, abs_of_pos htpos]
      linarith
  have hd := hball hdistq
  have hval0 : f11 ((0 : ℝ), (0 : ℝ)) = 0 := by unfold f11; simp
  have hvalq : f11 q = 1 / 2 := by
    dsimp [q]
    exact f11_diag t htne
  rw [hval0, hvalq] at hd
  rw [Real.dist_eq] at hd
  norm_num at hd

private lemma no_limit_f11 (L : ℝ) : ¬ Tendsto f11 (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 L) := by
  intro hL
  rw [Metric.tendsto_nhds] at hL
  have hev := hL (1 / 4) (by norm_num)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let t : ℝ := min (δ / 2) (1 / 2)
  have htpos : 0 < t := lt_min (by linarith) (by norm_num)
  have htδ : t < δ := by
    have h1 : t ≤ δ / 2 := min_le_left _ _
    linarith
  have htne : t ≠ 0 := htpos.ne'
  let q1 : ℝ × ℝ := (t, 0)
  let q2 : ℝ × ℝ := (t, t)
  have hq1 : dist q1 ((0 : ℝ), (0 : ℝ)) < δ := by
    rw [Prod.dist_eq]
    apply max_lt
    · have h1 : dist q1.1 (0 : ℝ) = |t| := by simp [q1]
      rw [h1, abs_of_pos htpos]
      linarith
    · simp [q1]
      linarith
  have hq2 : dist q2 ((0 : ℝ), (0 : ℝ)) < δ := by
    rw [Prod.dist_eq]
    apply max_lt
    · have h1 : dist q2.1 (0 : ℝ) = |t| := by simp [q2]
      rw [h1, abs_of_pos htpos]
      linarith
    · have h1 : dist q2.2 (0 : ℝ) = |t| := by simp [q2]
      rw [h1, abs_of_pos htpos]
      linarith
  have hq1ne : q1 ≠ ((0 : ℝ), (0 : ℝ)) := by
    intro h
    apply htne
    simpa [q1] using congrArg Prod.fst h
  have hq2ne : q2 ≠ ((0 : ℝ), (0 : ℝ)) := by
    intro h
    apply htne
    simpa [q2] using congrArg Prod.fst h
  have hd1 := hball hq1 hq1ne
  have hd2 := hball hq2 hq2ne
  have hv1 : f11 q1 = 0 := by
    dsimp [q1]
    exact f11_axis_x t
  have hv2 : f11 q2 = 1 / 2 := by
    dsimp [q2]
    exact f11_diag t htne
  rw [hv1] at hd1
  rw [hv2] at hd2
  have htri := dist_triangle (0 : ℝ) L (1 / 2)
  have h01 : dist (0 : ℝ) (1 / 2) = 1 / 2 := by norm_num [Real.dist_eq]
  have hc : dist L (1 / 2) = dist (1 / 2) L := dist_comm L (1 / 2)
  rw [h01, hc] at htri
  linarith

private lemma v11_unit : IsUnitDir11 v11 := by
  unfold IsUnitDir11 v11
  dsimp only
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsne]
  nlinarith

private lemma g11_zero : g11 0 = 0 := by
  unfold g11
  simp [f11]

private lemma g11_nonzero (t : ℝ) (ht : t ≠ 0) : g11 t = 1 / 2 := by
  unfold g11
  have hsne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hu : t * (1 / Real.sqrt 2) ≠ 0 := mul_ne_zero ht (div_ne_zero one_ne_zero hsne)
  exact f11_diag (t * (1 / Real.sqrt 2)) hu

private lemma not_differentiableAt_g11 : ¬ DifferentiableAt ℝ g11 0 := by
  intro hdiff
  have hcont : ContinuousAt g11 0 := hdiff.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (1 / 4) (by norm_num)
  let t : ℝ := min (δ / 2) (1 / 2)
  have htpos : 0 < t := lt_min (by linarith) (by norm_num)
  have htδ : t < δ := by
    have h1 : t ≤ δ / 2 := min_le_left _ _
    linarith
  have htne : t ≠ 0 := htpos.ne'
  have hdist : dist t (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
    linarith
  have hd := hball hdist
  have hg0 : g11 0 = 0 := g11_zero
  have hgt : g11 t = 1 / 2 := g11_nonzero t htne
  rw [hg0, hgt] at hd
  rw [Real.dist_eq] at hd
  norm_num at hd

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro hA
    exact not_continuousAt_f11 (hA f11 ((0 : ℝ), (0 : ℝ)) partialX_f11 partialY_f11)
  · intro hB
    obtain ⟨L, hL⟩ := hB f11 ((0 : ℝ), (0 : ℝ)) partialX_f11 partialY_f11
    exact no_limit_f11 L hL
  · intro hC
    have hdiff := hC f11 ((0 : ℝ), (0 : ℝ)) partialX_f11 partialY_f11 v11 v11_unit
    have hfun : (fun t : ℝ => f11 (((0 : ℝ), (0 : ℝ)).1 + t * v11.1,
        ((0 : ℝ), (0 : ℝ)).2 + t * v11.2)) = g11 := by
      funext t
      unfold g11 v11
      simp
    rw [hfun] at hdiff
    exact not_differentiableAt_g11 hdiff

end

end awesome_exams.ma127.final.y2024_spring.p1_1
