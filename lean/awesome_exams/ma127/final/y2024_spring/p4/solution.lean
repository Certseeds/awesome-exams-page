module

public import awesome_exams.ma127.final.y2024_spring.p4.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p4

open Filter

public section

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ t, g t = f t) (hder : f' = g') :
    HasDerivAt g g' x :=
  (h.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)).congr_deriv hder

private lemma hasDerivAt_f4_x (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => f4 (p.1 + t, p.2)) (2 * p.1 + p.2 ^ 2) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => p.1 + t) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add (p.1)
  have hpow : HasDerivAt (fun t : ℝ => (p.1 + t) ^ 2) (2 * p.1) 0 := by
    refine hasDerivAt_congr (hlin.pow 2) ?_ (by ring_nf)
    intro t
    simp [Pi.pow_apply]
  have hterm : HasDerivAt (fun t : ℝ => (p.1 + t) * p.2 ^ 2) (p.2 ^ 2) 0 := by
    refine hasDerivAt_congr (hlin.mul_const (p.2 ^ 2)) ?_ (by ring)
    intro t
    rfl
  have hconst : HasDerivAt (fun _ : ℝ => p.2 ^ 2 + 2) 0 0 := hasDerivAt_const 0 _
  have hsum : HasDerivAt
      (((fun t : ℝ => (p.1 + t) ^ 2) +
        (fun t : ℝ => (p.1 + t) * p.2 ^ 2)) +
        fun _ : ℝ => p.2 ^ 2 + 2) (2 * p.1 + p.2 ^ 2) 0 := by
    refine hasDerivAt_congr ((hpow.add hterm).add hconst) ?_ (by ring)
    intro t
    simp only [Pi.add_apply]
  refine hasDerivAt_congr hsum ?_ ?_
  · intro t
    simp only [Pi.add_apply]
    unfold f4
    ring
  · ring

private lemma hasDerivAt_f4_y (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => f4 (p.1, p.2 + t)) (2 * p.2 * (1 + p.1)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => p.2 + t) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add (p.2)
  have hpow : HasDerivAt (fun t : ℝ => (p.2 + t) ^ 2) (2 * p.2) 0 := by
    refine hasDerivAt_congr (hlin.pow 2) ?_ (by ring_nf)
    intro t
    simp [Pi.pow_apply]
  have hterm : HasDerivAt (fun t : ℝ => (1 + p.1) * (p.2 + t) ^ 2)
      ((1 + p.1) * (2 * p.2)) 0 := by
    refine hasDerivAt_congr (hpow.const_mul (1 + p.1)) ?_ (by ring)
    intro t
    rfl
  have hconst : HasDerivAt (fun _ : ℝ => p.1 ^ 2 + 2) 0 0 := hasDerivAt_const 0 _
  have hsum : HasDerivAt
      ((fun t : ℝ => (1 + p.1) * (p.2 + t) ^ 2) +
        fun _ : ℝ => p.1 ^ 2 + 2) ((1 + p.1) * (2 * p.2)) 0 := by
    refine hasDerivAt_congr (hterm.add hconst) ?_ (by ring)
    intro t
    simp only [Pi.add_apply]
  refine hasDerivAt_congr hsum ?_ ?_
  · intro t
    simp only [Pi.add_apply]
    unfold f4
    ring
  · ring

private lemma localMin_critical (p : ℝ × ℝ) (h : IsLocalMin f4 p) :
    (2 * p.1 + p.2 ^ 2 = 0) ∧ (2 * p.2 * (1 + p.1) = 0) := by
  have hxmin : IsLocalMin (fun t : ℝ => f4 (p.1 + t, p.2)) 0 := by
    have h0 : IsLocalMin f4 ((fun t : ℝ => (p.1 + t, p.2)) 0) := by
      simpa using h
    have hcomp := h0.comp_continuous (g := fun t : ℝ => (p.1 + t, p.2))
      (by fun_prop : ContinuousAt (fun t : ℝ => (p.1 + t, p.2)) 0)
    simpa [Function.comp_def] using hcomp
  have hx : 2 * p.1 + p.2 ^ 2 = 0 := hxmin.hasDerivAt_eq_zero (hasDerivAt_f4_x p)
  have hymin : IsLocalMin (fun t : ℝ => f4 (p.1, p.2 + t)) 0 := by
    have h0 : IsLocalMin f4 ((fun t : ℝ => (p.1, p.2 + t)) 0) := by
      simpa using h
    have hcomp := h0.comp_continuous (g := fun t : ℝ => (p.1, p.2 + t))
      (by fun_prop : ContinuousAt (fun t : ℝ => (p.1, p.2 + t)) 0)
    simpa [Function.comp_def] using hcomp
  have hy : 2 * p.2 * (1 + p.1) = 0 := hymin.hasDerivAt_eq_zero (hasDerivAt_f4_y p)
  exact ⟨hx, hy⟩

private lemma localMax_critical (p : ℝ × ℝ) (h : IsLocalMax f4 p) :
    (2 * p.1 + p.2 ^ 2 = 0) ∧ (2 * p.2 * (1 + p.1) = 0) := by
  have hxmax : IsLocalMax (fun t : ℝ => f4 (p.1 + t, p.2)) 0 := by
    have h0 : IsLocalMax f4 ((fun t : ℝ => (p.1 + t, p.2)) 0) := by
      simpa using h
    have hcomp := h0.comp_continuous (g := fun t : ℝ => (p.1 + t, p.2))
      (by fun_prop : ContinuousAt (fun t : ℝ => (p.1 + t, p.2)) 0)
    simpa [Function.comp_def] using hcomp
  have hx : 2 * p.1 + p.2 ^ 2 = 0 := hxmax.hasDerivAt_eq_zero (hasDerivAt_f4_x p)
  have hymax : IsLocalMax (fun t : ℝ => f4 (p.1, p.2 + t)) 0 := by
    have h0 : IsLocalMax f4 ((fun t : ℝ => (p.1, p.2 + t)) 0) := by
      simpa using h
    have hcomp := h0.comp_continuous (g := fun t : ℝ => (p.1, p.2 + t))
      (by fun_prop : ContinuousAt (fun t : ℝ => (p.1, p.2 + t)) 0)
    simpa [Function.comp_def] using hcomp
  have hy : 2 * p.2 * (1 + p.1) = 0 := hymax.hasDerivAt_eq_zero (hasDerivAt_f4_y p)
  exact ⟨hx, hy⟩

private lemma critical_cases (p : ℝ × ℝ)
    (hx : 2 * p.1 + p.2 ^ 2 = 0)
    (hy : 2 * p.2 * (1 + p.1) = 0) :
    p = ((0 : ℝ), (0 : ℝ)) ∨ (p.1 = -1 ∧ p.2 ^ 2 = 2) := by
  have hprod : p.2 * (1 + p.1) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hy0 | hx1
  · left
    have hpx : p.1 = 0 := by nlinarith
    ext
    · exact hpx
    · exact hy0
  · right
    have hp1 : p.1 = -1 := by linarith
    refine ⟨hp1, ?_⟩
    nlinarith

private lemma isLocalMin_zero : IsLocalMin f4 ((0 : ℝ), (0 : ℝ)) := by
  unfold IsLocalMin IsMinFilter
  have hmem : ∀ᶠ q : ℝ × ℝ in nhds ((0 : ℝ), (0 : ℝ)), (-1 : ℝ) < q.1 := by
    have hopen : IsOpen {q : ℝ × ℝ | (-1 : ℝ) < q.1} :=
      isOpen_lt continuous_const continuous_fst
    have hmem0 : ((0 : ℝ), (0 : ℝ)) ∈ {q : ℝ × ℝ | (-1 : ℝ) < q.1} := by
      simp
    exact hopen.mem_nhds hmem0
  filter_upwards [hmem] with q hq
  unfold f4
  have h1 : 0 ≤ q.1 ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (1 + q.1) * q.2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

private lemma not_isLocalMin_saddle (y : ℝ) (hy2 : y ^ 2 = 2) :
    ¬ IsLocalMin f4 ((-1 : ℝ), y) := by
  intro h
  unfold IsLocalMin IsMinFilter at h
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  let t : ℝ := min (ε / 4) (1 / 2)
  have htpos : 0 < t := lt_min (by linarith) (by norm_num)
  have htle1 : t ≤ 1 / 2 := min_le_right _ _
  have htle : t ≤ ε / 4 := min_le_left _ _
  have htlt1 : t < 1 := by linarith
  let q : ℝ × ℝ := (-1 + 2 * t, y * (1 - t))
  have hyabs : |y| ≤ 2 := by
    have hle : y ^ 2 ≤ (4 : ℝ) := by linarith
    have h := Real.abs_le_sqrt hle
    rwa [show Real.sqrt 4 = 2 by norm_num] at h
  have hdist : dist q ((-1 : ℝ), y) < ε := by
    rw [Prod.dist_eq]
    apply max_lt
    · have h1 : dist q.1 (-1 : ℝ) = |2 * t| := by
        simp [q]
      rw [h1, abs_of_pos (by linarith)]
      linarith
    · have h1 : dist q.2 y = |y * (1 - t) - y| := by
        rw [Real.dist_eq]
      have h2 : y * (1 - t) - y = -(y * t) := by ring
      rw [h1, h2, abs_neg, abs_mul, abs_of_pos htpos]
      calc |y| * t ≤ 2 * t := by nlinarith [abs_nonneg y]
        _ ≤ ε / 2 := by linarith
        _ < ε := by linarith
  have hle := hball hdist
  have hpval : f4 ((-1 : ℝ), y) = 3 := by
    unfold f4
    nlinarith [hy2]
  have hqval : f4 q = 3 + 4 * t ^ 2 * (t - 1) := by
    unfold f4
    dsimp [q]
    ring_nf
    rw [hy2]
    ring
  rw [hpval, hqval] at hle
  have ht2pos : 0 < t ^ 2 := sq_pos_of_pos htpos
  nlinarith

private lemma not_isLocalMax_zero : ¬ IsLocalMax f4 ((0 : ℝ), (0 : ℝ)) := by
  intro h
  unfold IsLocalMax IsMaxFilter at h
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  let t : ℝ := ε / 2
  have htpos : 0 < t := by positivity
  let q : ℝ × ℝ := (t, 0)
  have hdist : dist q ((0 : ℝ), (0 : ℝ)) < ε := by
    rw [Prod.dist_eq]
    apply max_lt
    · have h1 : dist q.1 (0 : ℝ) = |t| := by simp [q]
      rw [h1, abs_of_pos htpos]
      dsimp [t]
      linarith
    · simp [q]
      linarith
  have hle := hball hdist
  have hpval : f4 ((0 : ℝ), (0 : ℝ)) = 2 := by unfold f4; norm_num
  have hqval : f4 q = 2 + t ^ 2 := by unfold f4; dsimp [q]; ring
  rw [hpval, hqval] at hle
  have ht2pos : 0 < t ^ 2 := sq_pos_of_pos htpos
  nlinarith

private lemma not_isLocalMax_saddle (y : ℝ) (hy2 : y ^ 2 = 2) :
    ¬ IsLocalMax f4 ((-1 : ℝ), y) := by
  intro h
  unfold IsLocalMax IsMaxFilter at h
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  let t : ℝ := ε / 2
  have htpos : 0 < t := by positivity
  let q : ℝ × ℝ := (-1 + t, y)
  have hdist : dist q ((-1 : ℝ), y) < ε := by
    rw [Prod.dist_eq]
    apply max_lt
    · have h1 : dist q.1 (-1 : ℝ) = |t| := by simp [q]
      rw [h1, abs_of_pos htpos]
      dsimp [t]
      linarith
    · simpa [q] using hε
  have hle := hball hdist
  have hpval : f4 ((-1 : ℝ), y) = 3 := by unfold f4; nlinarith [hy2]
  have hqval : f4 q = 3 + t ^ 2 := by
    unfold f4
    dsimp [q]
    ring_nf
    rw [hy2]
    ring
  rw [hpval, hqval] at hle
  have ht2pos : 0 < t ^ 2 := sq_pos_of_pos htpos
  nlinarith

private lemma isLocalMin_iff (p : ℝ × ℝ) :
    IsLocalMin f4 p ↔ p = ((0 : ℝ), (0 : ℝ)) := by
  constructor
  · rintro h
    rcases p with ⟨x, y⟩
    have hcrit := localMin_critical (x, y) h
    rcases critical_cases (x, y) hcrit.1 hcrit.2 with hp | ⟨hx, hy2⟩
    · exact hp
    · exfalso
      dsimp at hx hy2
      rw [hx] at h
      exact not_isLocalMin_saddle y hy2 h
  · rintro rfl
    exact isLocalMin_zero

private lemma no_localMax (p : ℝ × ℝ) : ¬ IsLocalMax f4 p := by
  rcases p with ⟨x, y⟩
  intro h
  have hcrit := localMax_critical (x, y) h
  rcases critical_cases (x, y) hcrit.1 hcrit.2 with hp | ⟨hx, hy2⟩
  · rw [hp] at h
    exact not_isLocalMax_zero h
  · dsimp at hx hy2
    rw [hx] at h
    exact not_isLocalMax_saddle y hy2 h

theorem p4 : p4_stmt := by
  refine ⟨isLocalMin_iff, no_localMax, ?_⟩
  unfold f4
  norm_num

end

end awesome_exams.ma127.final.y2024_spring.p4
