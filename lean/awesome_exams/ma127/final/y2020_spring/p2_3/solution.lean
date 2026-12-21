module

public import awesome_exams.ma127.final.y2020_spring.p2_3.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p2_3

open Filter
open scoped Topology

public section

private lemma hasDerivAt_quad (c l q : ℝ) :
    HasDerivAt (fun t : ℝ => c + l * t + q * t ^ 2) l 0 := by
  have h1 : HasDerivAt (fun t : ℝ => l * t) l 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul l
  have h2 : HasDerivAt (fun t : ℝ => q * t ^ 2) 0 0 := by
    have h := (hasDerivAt_pow 2 (0 : ℝ)).const_mul q
    simpa using h
  have hsum := h1.add h2
  have hconst := hsum.const_add c
  convert hconst using 1
  · funext t
    simp only [Pi.add_apply]
    ring
  · simp

private lemma hasDerivAt_plane_x (a b x y : ℝ) :
    HasDerivAt (fun t : ℝ => planeFunc2_3 a b (x + t, y))
      (3 - 2 * a * x - 2 * b * y) 0 := by
  have h := hasDerivAt_quad (c := planeFunc2_3 a b (x, y))
    (l := 3 - 2 * a * x - 2 * b * y) (q := -a)
  convert h using 1
  funext t
  unfold planeFunc2_3 f2_3
  ring

private lemma hasDerivAt_plane_y (a b x y : ℝ) :
    HasDerivAt (fun t : ℝ => planeFunc2_3 a b (x, y + t))
      (4 - 4 * a * y - 2 * b * x) 0 := by
  have h := hasDerivAt_quad (c := planeFunc2_3 a b (x, y))
    (l := 4 - 4 * a * y - 2 * b * x) (q := -2 * a)
  convert h using 1
  funext t
  unfold planeFunc2_3 f2_3
  ring

private lemma isLocalMax_slice {a b : ℝ} {p : ℝ × ℝ}
    (h : IsLocalMax (planeFunc2_3 a b) p) (h1 h2 : ℝ) :
    IsLocalMax (fun t : ℝ => planeFunc2_3 a b (p.1 + t * h1, p.2 + t * h2)) 0 := by
  have g0 : (fun t : ℝ => (p.1 + t * h1, p.2 + t * h2)) 0 = p := by
    ext <;> simp
  have cont : ContinuousAt (fun t : ℝ => (p.1 + t * h1, p.2 + t * h2)) 0 := by fun_prop
  have h' : IsLocalMax (planeFunc2_3 a b) ((fun t : ℝ => (p.1 + t * h1, p.2 + t * h2)) 0) := by
    simpa [g0] using h
  have hcomp : IsLocalMax ((planeFunc2_3 a b) ∘
      fun t : ℝ => (p.1 + t * h1, p.2 + t * h2)) 0 :=
    IsLocalMax.comp_continuous (f := planeFunc2_3 a b)
      (g := fun t : ℝ => (p.1 + t * h1, p.2 + t * h2)) (b := 0)
      (by
        have hg0 : (p.1 + (0 : ℝ) * h1, p.2 + (0 : ℝ) * h2) = p := by
          ext <;> simp
        rw [hg0]
        exact h) cont
  simpa [Function.comp_def] using hcomp

private lemma nonneg_of_localMax_affine_quad {c Q : ℝ}
    (h : IsLocalMax (fun t : ℝ => c - Q * t ^ 2) 0) : 0 ≤ Q := by
  by_contra hQ
  have hQneg : Q < 0 := lt_of_not_ge hQ
  unfold IsLocalMax IsMaxFilter at h
  rw [Metric.eventually_nhds_iff] at h
  rcases h with ⟨ε, hεpos, hε⟩
  let t : ℝ := min (ε / 2) 1
  have htpos : 0 < t := lt_min (by positivity) one_pos
  have htdist : dist t (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
    have hle : t ≤ ε / 2 := min_le_left _ _
    linarith
  have hle := hε htdist
  simp only at hle
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
  have hprodneg : Q * t ^ 2 < 0 := mul_neg_of_neg_of_pos hQneg ht2
  linarith

private lemma p2_3_forward (a b : ℝ)
    (hex : ∃ p : ℝ × ℝ, IsLocalMax (planeFunc2_3 a b) p) :
    b ^ 2 < 2 * a ^ 2 ∧ 0 < a := by
  rcases hex with ⟨p, hp⟩
  have hslice_x : IsLocalMax (fun t : ℝ => planeFunc2_3 a b (p.1 + t, p.2)) 0 := by
    have h := isLocalMax_slice hp 1 0
    simpa using h
  have hslice_y : IsLocalMax (fun t : ℝ => planeFunc2_3 a b (p.1, p.2 + t)) 0 := by
    have h := isLocalMax_slice hp 0 1
    simpa using h
  have hL1 : 3 - 2 * a * p.1 - 2 * b * p.2 = 0 := by
    have hd := hslice_x.deriv_eq_zero
    have hder := hasDerivAt_plane_x a b p.1 p.2
    rw [hder.deriv] at hd
    exact hd
  have hL2 : 4 - 4 * a * p.2 - 2 * b * p.1 = 0 := by
    have hd := hslice_y.deriv_eq_zero
    have hder := hasDerivAt_plane_y a b p.1 p.2
    rw [hder.deriv] at hd
    exact hd
  have hQnonneg : ∀ h1 h2 : ℝ,
      0 ≤ a * h1 ^ 2 + 2 * b * h1 * h2 + 2 * a * h2 ^ 2 := by
    intro h1 h2
    set Q : ℝ := a * h1 ^ 2 + 2 * b * h1 * h2 + 2 * a * h2 ^ 2
    have hslice := isLocalMax_slice hp h1 h2
    have hkey : ∀ t : ℝ,
        planeFunc2_3 a b (p.1 + t * h1, p.2 + t * h2) - planeFunc2_3 a b p =
          t * ((3 - 2 * a * p.1 - 2 * b * p.2) * h1 +
            (4 - 4 * a * p.2 - 2 * b * p.1) * h2) - t ^ 2 * Q := by
      intro t
      unfold planeFunc2_3 f2_3
      dsimp only [Q]
      ring
    have heq : (fun t : ℝ => planeFunc2_3 a b (p.1 + t * h1, p.2 + t * h2)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => planeFunc2_3 a b p - Q * t ^ 2) := by
      filter_upwards with t
      have hk := hkey t
      rw [hL1, hL2] at hk
      nlinarith [hk]
    have hQloc : IsLocalMax (fun t : ℝ => planeFunc2_3 a b p - Q * t ^ 2) 0 :=
      (heq.isLocalMax_iff).mp hslice
    exact nonneg_of_localMax_affine_quad hQloc
  have ha_nonneg : 0 ≤ a := by
    have h := hQnonneg 1 0
    norm_num at h
    exact h
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hb1 : 0 ≤ 2 * b := by
      have h := hQnonneg 1 1
      rw [ha0] at h
      norm_num at h ⊢
      exact h
    have hb2 : 0 ≤ -2 * b := by
      have h := hQnonneg 1 (-1)
      rw [ha0] at h
      norm_num at h ⊢
      exact h
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0] at hL1
    norm_num at hL1
  have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha_ne)
  have hba : 0 ≤ a * (2 * a ^ 2 - b ^ 2) := by
    have h := hQnonneg (-b) a
    have hEq : a * (-b) ^ 2 + 2 * b * (-b) * a + 2 * a * a ^ 2 =
        a * (2 * a ^ 2 - b ^ 2) := by ring
    rwa [hEq] at h
  have hb_le : b ^ 2 ≤ 2 * a ^ 2 := by
    by_contra hlt
    have hneg : a * (2 * a ^ 2 - b ^ 2) < 0 := by
      have hlt' : 2 * a ^ 2 - b ^ 2 < 0 := by linarith
      exact mul_neg_of_pos_of_neg ha_pos hlt'
    linarith
  refine ⟨?_, ha_pos⟩
  by_contra hnot
  have hb_eq : b ^ 2 = 2 * a ^ 2 := le_antisymm hb_le (le_of_not_gt hnot)
  have hEq1 : 2 * a * p.1 + 2 * b * p.2 = 3 := by linarith
  have hEq2 : 2 * b * p.1 + 4 * a * p.2 = 4 := by linarith
  have hmul1 : b * (2 * a * p.1 + 2 * b * p.2) = 3 * b := by
    rw [hEq1]
    ring
  have hmul2 : a * (2 * b * p.1 + 4 * a * p.2) = 4 * a := by
    rw [hEq2]
    ring
  have hdiff : (2 * b ^ 2 - 4 * a ^ 2) * p.2 = 3 * b - 4 * a := by
    nlinarith [hmul1, hmul2]
  rw [hb_eq] at hdiff
  have h3b4a : 3 * b = 4 * a := by linarith
  have hsq : (3 * b) ^ 2 = (4 * a) ^ 2 := by rw [h3b4a]
  have ha2 : a ^ 2 = 0 := by nlinarith [hsq, hb_eq]
  have ha0 : a = 0 := sq_eq_zero_iff.mp ha2
  linarith

private lemma p2_3_backward (a b : ℝ) (hb2 : b ^ 2 < 2 * a ^ 2) (ha0 : 0 < a) :
    ∃ p : ℝ × ℝ, IsLocalMax (planeFunc2_3 a b) p := by
  set D : ℝ := 2 * a ^ 2 - b ^ 2 with hDdef
  have hDpos : 0 < D := by
    dsimp [D]
    linarith
  have hDne : D ≠ 0 := hDpos.ne'
  set p : ℝ × ℝ := ((3 * a - 2 * b) / D, (4 * a - 3 * b) / (2 * D)) with hpdef
  have hcritx : 3 - 2 * a * p.1 - 2 * b * p.2 = 0 := by
    dsimp only [p]
    field_simp [hDne]
    rw [hDdef]
    ring
  have hcrity : 4 - 4 * a * p.2 - 2 * b * p.1 = 0 := by
    dsimp only [p]
    field_simp [hDne]
    rw [hDdef]
    ring
  refine ⟨p, ?_⟩
  unfold IsLocalMax IsMaxFilter
  refine Eventually.of_forall fun q => ?_
  unfold planeFunc2_3
  have hQ : 0 ≤ a * (q.1 - p.1) ^ 2 + 2 * b * (q.1 - p.1) * (q.2 - p.2) +
      2 * a * (q.2 - p.2) ^ 2 := by
    have hDecomp : a * (q.1 - p.1) ^ 2 + 2 * b * (q.1 - p.1) * (q.2 - p.2) +
        2 * a * (q.2 - p.2) ^ 2 =
        (1 / a) * (a * (q.1 - p.1) + b * (q.2 - p.2)) ^ 2 +
          ((2 * a ^ 2 - b ^ 2) / a) * (q.2 - p.2) ^ 2 := by
      field_simp [ha0.ne']
      ring
    rw [hDecomp]
    have h1 : 0 ≤ (1 / a) * (a * (q.1 - p.1) + b * (q.2 - p.2)) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have h2 : 0 ≤ ((2 * a ^ 2 - b ^ 2) / a) * (q.2 - p.2) ^ 2 :=
      mul_nonneg (div_pos hDpos ha0).le (sq_nonneg _)
    linarith
  have hexp : f2_3 a b q.1 q.2 - f2_3 a b p.1 p.2 =
      (3 - 2 * a * p.1 - 2 * b * p.2) * (q.1 - p.1) +
        (4 - 4 * a * p.2 - 2 * b * p.1) * (q.2 - p.2) -
        (a * (q.1 - p.1) ^ 2 + 2 * b * (q.1 - p.1) * (q.2 - p.2) +
          2 * a * (q.2 - p.2) ^ 2) := by
    unfold f2_3
    ring
  rw [hcritx, hcrity] at hexp
  linarith

private lemma p2_3_no_localMin (a b : ℝ) (ha0 : 0 < a) :
    ¬ ∃ q : ℝ × ℝ, IsLocalMin (planeFunc2_3 a b) q := by
  rintro ⟨q, hq⟩
  have hcont : ContinuousAt (fun t : ℝ => (q.1 + t, q.2)) 0 := by fun_prop
  have hslice : IsLocalMin (fun t : ℝ => planeFunc2_3 a b (q.1 + t, q.2)) 0 := by
    have hcomp : IsLocalMin ((planeFunc2_3 a b) ∘ fun t : ℝ => (q.1 + t, q.2)) 0 :=
      IsLocalMin.comp_continuous (f := planeFunc2_3 a b)
        (g := fun t : ℝ => (q.1 + t, q.2)) (b := 0) (by simpa using hq) hcont
    simpa [Function.comp_def] using hcomp
  have hL1 : 3 - 2 * a * q.1 - 2 * b * q.2 = 0 := by
    have hd := hslice.deriv_eq_zero
    rw [(hasDerivAt_plane_x a b q.1 q.2).deriv] at hd
    exact hd
  unfold IsLocalMin IsMinFilter at hslice
  rw [Metric.eventually_nhds_iff] at hslice
  rcases hslice with ⟨ε, hεpos, hε⟩
  let t : ℝ := min (ε / 2) 1
  have htpos : 0 < t := lt_min (by positivity) one_pos
  have htdist : dist t (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
    have hle : t ≤ ε / 2 := min_le_left _ _
    linarith
  have hle := hε htdist
  simp only [add_zero, Prod.mk.eta] at hle
  have hexp : planeFunc2_3 a b (q.1 + t, q.2) - planeFunc2_3 a b q =
      (3 - 2 * a * q.1 - 2 * b * q.2) * t - a * t ^ 2 := by
    unfold planeFunc2_3 f2_3
    ring
  rw [hL1, zero_mul, zero_sub] at hexp
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
  have hat2 : 0 < a * t ^ 2 := mul_pos ha0 ht2
  linarith

theorem p2_3 : p2_3_stmt := by
  intro a b
  constructor
  · rintro ⟨hex, _⟩
    exact p2_3_forward a b hex
  · rintro ⟨hb2, ha0⟩
    exact ⟨p2_3_backward a b hb2 ha0, p2_3_no_localMin a b ha0⟩

end

end awesome_exams.ma127.final.y2020_spring.p2_3
