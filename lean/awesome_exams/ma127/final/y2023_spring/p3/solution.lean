module

public import awesome_exams.ma127.final.y2023_spring.p3.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p3

open Filter
open scoped Topology

public section

private lemma deriv_along_x (a b : ℝ) :
    HasDerivAt (fun t : ℝ => f3 (a + t, b)) (3 * a ^ 2 - 3) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => a + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  have hpow : HasDerivAt (fun t : ℝ => (a + t) ^ 3) (3 * a ^ 2) 0 := by
    convert hlin.pow 3 using 1
    norm_num
  have hlin2 : HasDerivAt (fun t : ℝ => -3 * t) (-3) 0 := by
    simpa using hasDerivAt_const_mul (x := (0 : ℝ)) (-3)
  have hconst : HasDerivAt (fun _ : ℝ => 2 * b ^ 2 - 12 * b - 3 * a) 0 0 :=
    hasDerivAt_const (0 : ℝ) _
  have hfun : (fun t : ℝ => f3 (a + t, b)) =
      fun t : ℝ => (a + t) ^ 3 + -3 * t + (2 * b ^ 2 - 12 * b - 3 * a) := by
    funext t
    unfold f3
    ring
  rw [hfun]
  convert (hpow.add hlin2).add hconst using 1
  ring

private lemma deriv_along_y (a b : ℝ) :
    HasDerivAt (fun t : ℝ => f3 (a, b + t)) (4 * b - 12) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => b + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add b
  have hpow : HasDerivAt (fun t : ℝ => (b + t) ^ 2) (2 * b) 0 := by
    convert hlin.pow 2 using 1
    norm_num
  have htwo : HasDerivAt (fun t : ℝ => 2 * (b + t) ^ 2) (2 * (2 * b)) 0 :=
    hpow.const_mul 2
  have hlin2 : HasDerivAt (fun t : ℝ => -12 * t) (-12) 0 := by
    simpa using hasDerivAt_const_mul (x := (0 : ℝ)) (-12)
  have hconst : HasDerivAt (fun _ : ℝ => a ^ 3 - 3 * a - 12 * b) 0 0 :=
    hasDerivAt_const (0 : ℝ) _
  have hfun : (fun t : ℝ => f3 (a, b + t)) =
      fun t : ℝ => 2 * (b + t) ^ 2 + -12 * t + (a ^ 3 - 3 * a - 12 * b) := by
    funext t
    unfold f3
    ring
  rw [hfun]
  convert (htwo.add hlin2).add hconst using 1
  ring

private lemma stationary_min {p : ℝ × ℝ} (h : IsLocalMin f3 p) :
    (p.1 = 1 ∨ p.1 = -1) ∧ p.2 = 3 := by
  have hminx : IsLocalMin (fun t : ℝ => f3 (p.1 + t, p.2)) 0 := by
    have hg : ContinuousAt (fun t : ℝ => (p.1 + t, p.2)) (0 : ℝ) := by fun_prop
    have h0 : IsLocalMin f3 ((fun t : ℝ => (p.1 + t, p.2)) 0) := by simpa using h
    have hcomp := IsLocalMin.comp_continuous (f := f3) (g := fun t : ℝ => (p.1 + t, p.2))
      (b := (0 : ℝ)) h0 hg
    simpa [Function.comp_def] using hcomp
  have hzero_x := hminx.hasDerivAt_eq_zero (deriv_along_x p.1 p.2)
  have hminy : IsLocalMin (fun t : ℝ => f3 (p.1, p.2 + t)) 0 := by
    have hg : ContinuousAt (fun t : ℝ => (p.1, p.2 + t)) (0 : ℝ) := by fun_prop
    have h0 : IsLocalMin f3 ((fun t : ℝ => (p.1, p.2 + t)) 0) := by simpa using h
    have hcomp := IsLocalMin.comp_continuous (f := f3) (g := fun t : ℝ => (p.1, p.2 + t))
      (b := (0 : ℝ)) h0 hg
    simpa [Function.comp_def] using hcomp
  have hzero_y := hminy.hasDerivAt_eq_zero (deriv_along_y p.1 p.2)
  constructor
  · have hsq : p.1 ^ 2 = 1 := by nlinarith
    exact sq_eq_one_iff.mp hsq
  · nlinarith

private lemma stationary_max {p : ℝ × ℝ} (h : IsLocalMax f3 p) :
    (p.1 = 1 ∨ p.1 = -1) ∧ p.2 = 3 := by
  have hmaxx : IsLocalMax (fun t : ℝ => f3 (p.1 + t, p.2)) 0 := by
    have hg : ContinuousAt (fun t : ℝ => (p.1 + t, p.2)) (0 : ℝ) := by fun_prop
    have h0 : IsLocalMax f3 ((fun t : ℝ => (p.1 + t, p.2)) 0) := by simpa using h
    have hcomp := IsLocalMax.comp_continuous (f := f3) (g := fun t : ℝ => (p.1 + t, p.2))
      (b := (0 : ℝ)) h0 hg
    simpa [Function.comp_def] using hcomp
  have hzero_x := hmaxx.hasDerivAt_eq_zero (deriv_along_x p.1 p.2)
  have hmaxy : IsLocalMax (fun t : ℝ => f3 (p.1, p.2 + t)) 0 := by
    have hg : ContinuousAt (fun t : ℝ => (p.1, p.2 + t)) (0 : ℝ) := by fun_prop
    have h0 : IsLocalMax f3 ((fun t : ℝ => (p.1, p.2 + t)) 0) := by simpa using h
    have hcomp := IsLocalMax.comp_continuous (f := f3) (g := fun t : ℝ => (p.1, p.2 + t))
      (b := (0 : ℝ)) h0 hg
    simpa [Function.comp_def] using hcomp
  have hzero_y := hmaxy.hasDerivAt_eq_zero (deriv_along_y p.1 p.2)
  constructor
  · have hsq : p.1 ^ 2 = 1 := by nlinarith
    exact sq_eq_one_iff.mp hsq
  · nlinarith

private lemma localMin_one_three : IsLocalMin f3 ((1 : ℝ), (3 : ℝ)) := by
  unfold IsLocalMin IsMinFilter
  rw [Metric.eventually_nhds_iff]
  refine ⟨1, one_pos, ?_⟩
  intro q hq
  have hdist : max (dist q.1 (1 : ℝ)) (dist q.2 (3 : ℝ)) < 1 := by
    simpa [Prod.dist_eq] using hq
  have hx1 : dist q.1 (1 : ℝ) < 1 := lt_of_le_of_lt (le_max_left _ _) hdist
  have hxabs : |q.1 - 1| < 1 := by simpa [Real.dist_eq] using hx1
  have hxlo : -1 < q.1 - 1 := (abs_lt.mp hxabs).1
  have hdiff : f3 q - f3 ((1 : ℝ), (3 : ℝ)) =
      (q.1 - 1) ^ 2 * (3 + (q.1 - 1)) + 2 * (q.2 - 3) ^ 2 := by
    unfold f3
    ring
  have h1 : 0 ≤ (q.1 - 1) ^ 2 * (3 + (q.1 - 1)) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ 2 * (q.2 - 3) ^ 2 := by positivity
  linarith

private lemma not_localMin_neg_one_three : ¬ IsLocalMin f3 ((-1 : ℝ), (3 : ℝ)) := by
  intro h
  unfold IsLocalMin IsMinFilter at h
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  let t : ℝ := min (ε / 2) 1
  have htpos : 0 < t := lt_min (half_pos hε) one_pos
  have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have ht3 : t < 3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let q : ℝ × ℝ := (-1 + t, 3)
  have hdist : dist q ((-1 : ℝ), (3 : ℝ)) < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · have : dist q.1 (-1 : ℝ) = |q.1 - (-1)| := Real.dist_eq _ _
      rw [this]
      have hq1 : q.1 - (-1) = t := by dsimp [q]; ring
      rw [hq1, abs_of_pos htpos]
      exact htε
    · simpa [q] using hε
  have hineq := hball hdist
  have hdiff : f3 q - f3 ((-1 : ℝ), (3 : ℝ)) = -(t ^ 2 * (3 - t)) := by
    dsimp [q]
    unfold f3
    ring
  have hneg : 0 < t ^ 2 * (3 - t) :=
    mul_pos (pow_pos htpos 2) (by linarith)
  linarith

private lemma not_localMax_one_three : ¬ IsLocalMax f3 ((1 : ℝ), (3 : ℝ)) := by
  intro h
  unfold IsLocalMax IsMaxFilter at h
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  let t : ℝ := min (ε / 2) 1
  have htpos : 0 < t := lt_min (half_pos hε) one_pos
  have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let q : ℝ × ℝ := (1 + t, 3)
  have hdist : dist q ((1 : ℝ), (3 : ℝ)) < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · have : dist q.1 (1 : ℝ) = |q.1 - 1| := Real.dist_eq _ _
      rw [this]
      have hq1 : q.1 - 1 = t := by dsimp [q]; ring
      rw [hq1, abs_of_pos htpos]
      exact htε
    · simpa [q] using hε
  have hineq := hball hdist
  have hdiff : f3 q - f3 ((1 : ℝ), (3 : ℝ)) = 3 * t ^ 2 + t ^ 3 := by
    dsimp [q]
    unfold f3
    ring
  have hpos : 0 < 3 * t ^ 2 + t ^ 3 := by positivity
  linarith

private lemma not_localMax_neg_one_three : ¬ IsLocalMax f3 ((-1 : ℝ), (3 : ℝ)) := by
  intro h
  unfold IsLocalMax IsMaxFilter at h
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  let t : ℝ := min (ε / 2) 1
  have htpos : 0 < t := lt_min (half_pos hε) one_pos
  have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let q : ℝ × ℝ := (-1, 3 + t)
  have hdist : dist q ((-1 : ℝ), (3 : ℝ)) < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · simpa [q] using hε
    · have : dist q.2 (3 : ℝ) = |q.2 - 3| := Real.dist_eq _ _
      rw [this]
      have hq2 : q.2 - 3 = t := by dsimp [q]; ring
      rw [hq2, abs_of_pos htpos]
      exact htε
  have hineq := hball hdist
  have hdiff : f3 q - f3 ((-1 : ℝ), (3 : ℝ)) = 2 * t ^ 2 := by
    dsimp [q]
    unfold f3
    ring
  have hpos : 0 < 2 * t ^ 2 := by positivity
  linarith

private lemma value_at_one_three : f3 ((1 : ℝ), (3 : ℝ)) = -20 := by
  unfold f3
  norm_num

theorem p3 : p3_stmt := by
  unfold p3_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨hx, hy⟩ := stationary_min hp
      rcases hx with hx | hx
      · exact Prod.ext hx hy
      · exfalso
        have hpeq : p = ((-1 : ℝ), (3 : ℝ)) := Prod.ext hx hy
        exact not_localMin_neg_one_three (hpeq ▸ hp)
    · intro hp
      rw [hp]
      exact localMin_one_three
  · intro p hp
    obtain ⟨hx, hy⟩ := stationary_max hp
    rcases hx with hx | hx
    · have hpeq : p = ((1 : ℝ), (3 : ℝ)) := Prod.ext hx hy
      exact not_localMax_one_three (hpeq ▸ hp)
    · have hpeq : p = ((-1 : ℝ), (3 : ℝ)) := Prod.ext hx hy
      exact not_localMax_neg_one_three (hpeq ▸ hp)
  · exact value_at_one_three

end

end awesome_exams.ma127.final.y2023_spring.p3
