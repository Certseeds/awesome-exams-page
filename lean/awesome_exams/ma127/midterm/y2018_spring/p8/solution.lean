module

public import awesome_exams.ma127.midterm.y2018_spring.p8.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p8

open scoped Topology

@[expose] public section

private lemma hasFDerivAt_f8 (p : ℝ × ℝ) :
    HasFDerivAt f8
      ((4 * p.1 ^ 3 + 4 * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (4 * p.2 ^ 3 + 4 * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hx4 : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 4)
      ((4 * p.1 ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h := h1.pow 4
    convert h using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hy4 : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 4)
      ((4 * p.2 ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := h2.pow 4
    convert h using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hprod : HasFDerivAt (fun q : ℝ × ℝ => q.1 * q.2)
      (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := h1.mul h2
    convert h using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
    ring_nf
  have hprod4 : HasFDerivAt (fun q : ℝ × ℝ => 4 * (q.1 * q.2))
      ((4 * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (4 * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := hprod.const_mul 4
    convert h using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
    ring
  have h := (hx4.fun_add hy4).fun_add hprod4
  have hfun : f8 = fun q : ℝ × ℝ => (q.1 ^ 4 + q.2 ^ 4) + 4 * (q.1 * q.2) := by
    funext q
    unfold f8
    ring
  rw [hfun]
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp
  ring

private lemma fderiv_f8_apply (x y : ℝ) :
    fderiv ℝ f8 (x, y) =
      (4 * x ^ 3 + 4 * y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (4 * y ^ 3 + 4 * x) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  rw [(hasFDerivAt_f8 (x, y)).fderiv]

private lemma clm_eq_zero_iff (A B : ℝ) :
    A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ = 0 ↔
      A = 0 ∧ B = 0 := by
  constructor
  · intro h
    constructor
    · have h1 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) h
      simpa using h1
    · have h2 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) h
      simpa using h2
  · rintro ⟨rfl, rfl⟩
    simp

private lemma critical_iff (x y : ℝ) :
    (4 * x ^ 3 + 4 * y = 0 ∧ 4 * y ^ 3 + 4 * x = 0) ↔
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hx3 : x ^ 3 = -y := by linarith
    have hy3 : y ^ 3 = -x := by linarith
    have hx9 : x ^ 9 = x := by
      calc
        x ^ 9 = (x ^ 3) ^ 3 := by ring
        _ = (-y) ^ 3 := by rw [hx3]
        _ = -(y ^ 3) := by ring
        _ = -(-x) := by rw [hy3]
        _ = x := by ring
    have hfac : x * (x ^ 8 - 1) = 0 := by
      have hsub : x ^ 9 - x = 0 := by linarith
      rw [← hsub]
      ring
    rcases mul_eq_zero.mp hfac with hx0 | hx8
    · left
      have hy0 : y = 0 := by
        have hy3' : y ^ 3 = 0 := by rw [hy3, hx0]; simp
        exact eq_zero_of_pow_eq_zero hy3'
      exact ⟨hx0, hy0⟩
    · have hx8' : x ^ 8 = 1 := by linarith
      have hx : x = 1 ∨ x = -1 := by
        have h := (pow_eq_one_iff_of_ne_zero (a := x) (n := 8) (by norm_num)).mp hx8'
        rcases h with h1 | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      rcases hx with rfl | rfl
      · right; left
        refine ⟨rfl, ?_⟩
        have hy3' : y ^ 3 = (-1 : ℝ) := by
          rw [hy3]
        exact ((pow_eq_neg_one_iff (a := y) (n := 3)).mp hy3').1
      · right; right
        refine ⟨rfl, ?_⟩
        have hy3' : y ^ 3 = (1 : ℝ) := by
          rw [hy3]
          norm_num
        have h := (pow_eq_one_iff_of_ne_zero (a := y) (n := 3) (by norm_num)).mp hy3'
        rcases h with h1 | ⟨h1, he⟩
        · exact h1
        · exfalso
          exact (by decide : ¬ Even 3) he
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · norm_num
    · norm_num
    · norm_num

private lemma fderiv_f8_eq_zero_iff (x y : ℝ) :
    fderiv ℝ f8 (x, y) = 0 ↔
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) := by
  rw [fderiv_f8_apply]
  exact (clm_eq_zero_iff _ _).trans (critical_iff x y)

private lemma f8_add_two (p : ℝ × ℝ) :
    f8 p + 2 = (p.1 ^ 2 - p.2 ^ 2) ^ 2 + 2 * (p.1 * p.2 + 1) ^ 2 := by
  unfold f8
  ring

private lemma f8_ge_neg_two (p : ℝ × ℝ) : -2 ≤ f8 p := by
  have h := f8_add_two p
  have h1 : 0 ≤ (p.1 ^ 2 - p.2 ^ 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * (p.1 * p.2 + 1) ^ 2 := by positivity
  linarith

private lemma isLocalMin_of_global_min (a : ℝ × ℝ) (ha : f8 a = -2) :
    IsLocalMin f8 a := by
  unfold IsLocalMin IsMinFilter
  filter_upwards with p
  rw [ha]
  exact f8_ge_neg_two p

private lemma not_isLocalMin_f8_zero : ¬ IsLocalMin f8 (0, 0) := by
  intro h
  unfold IsLocalMin IsMinFilter at h
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  set t := min (ε / 2) (1 / 2) with htdef
  have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht_lt_eps : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht2lt : t ^ 2 < 1 := by nlinarith [ht_pos, ht_lt_one]
  have hdist : dist (t, -t) ((0 : ℝ), (0 : ℝ)) < ε := by
    rw [Prod.dist_eq]
    have h1 : dist t (0 : ℝ) = t := by
      rw [Real.dist_eq]
      simp [abs_of_pos ht_pos]
    have h2 : dist (-t) (0 : ℝ) = t := by
      rw [Real.dist_eq]
      simp [abs_of_pos ht_pos]
    rw [h1, h2]
    simpa using ht_lt_eps
  have hineq := hball hdist
  have hf0 : f8 ((0 : ℝ), (0 : ℝ)) = 0 := by norm_num [f8]
  have hval : f8 (t, -t) = 2 * t ^ 4 - 4 * t ^ 2 := by
    unfold f8
    ring
  have hneg : f8 (t, -t) < 0 := by
    rw [hval]
    have hprod : 2 * t ^ 2 * (t ^ 2 - 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    nlinarith [hprod]
  rw [hf0] at hineq
  linarith

private lemma not_isLocalMax_f8_zero : ¬ IsLocalMax f8 (0, 0) := by
  intro h
  unfold IsLocalMax IsMaxFilter at h
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  set t := min (ε / 2) (1 / 2) with htdef
  have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht_lt_eps : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hdist : dist (t, (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) < ε := by
    rw [Prod.dist_eq]
    have h1 : dist t (0 : ℝ) = t := by
      rw [Real.dist_eq]
      simp [abs_of_pos ht_pos]
    have h2 : dist (0 : ℝ) (0 : ℝ) = 0 := by simp
    rw [h1, h2, max_eq_left (le_of_lt ht_pos)]
    exact ht_lt_eps
  have hineq := hball hdist
  have hf0 : f8 ((0 : ℝ), (0 : ℝ)) = 0 := by norm_num [f8]
  have hval : f8 (t, 0) = t ^ 4 := by
    unfold f8
    ring
  have hpos : 0 < t ^ 4 := pow_pos ht_pos 4
  rw [hf0, hval] at hineq
  linarith

theorem p8 : p8_stmt := by
  unfold p8_stmt
  constructor
  · intro x y
    exact fderiv_f8_eq_zero_iff x y
  constructor
  · constructor
    · exact not_isLocalMin_f8_zero
    · exact not_isLocalMax_f8_zero
  · constructor
    · exact isLocalMin_of_global_min (1, -1) (by norm_num [f8])
    · exact isLocalMin_of_global_min (-1, 1) (by norm_num [f8])

end

end awesome_exams.ma127.midterm.y2018_spring.p8
