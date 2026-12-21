module

public import awesome_exams.ma127.final.y2019_spring.p2_4.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p2_4

open Filter
open scoped Topology

public section

private lemma hasFDerivAt_f2_4 (p : ℝ × ℝ) :
    HasFDerivAt f2_4
      ((8 * p.1 ^ 3 - 4 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (4 * p.2 ^ 3 - 4 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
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
  have hx2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h := h1.pow 2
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
  have hy2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 2)
      ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := h2.pow 2
    convert h using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hx : HasFDerivAt (fun q : ℝ × ℝ => 2 * q.1 ^ 4 - 2 * q.1 ^ 2)
      ((8 * p.1 ^ 3 - 4 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h := (hx4.const_mul 2).sub (hx2.const_mul 2)
    convert h using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
    ring_nf
  have hy : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 4 - 2 * q.2 ^ 2)
      ((4 * p.2 ^ 3 - 4 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := hy4.sub (hy2.const_mul 2)
    convert h using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
    ring_nf
  have h := hx.add hy
  have hfun : f2_4 = fun q : ℝ × ℝ => (2 * q.1 ^ 4 - 2 * q.1 ^ 2) +
      (q.2 ^ 4 - 2 * q.2 ^ 2) := by
    ext q
    unfold f2_4
    ring
  rw [hfun]
  exact h

private lemma fderiv_f2_4_eq_zero :
    fderiv ℝ f2_4 ((0 : ℝ), (-1 : ℝ)) = 0 := by
  rw [(hasFDerivAt_f2_4 ((0 : ℝ), (-1 : ℝ))).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp
  norm_num

private lemma tendsto_one_div_add_two :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).comp
    (tendsto_add_atTop_nat 2)
  simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h

private lemma one_div_add_two_mem_Ioo (n : ℕ) :
    (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 2) ∧ (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

private lemma not_isLocalMin_f2_4 :
    ¬ IsLocalMin f2_4 ((0 : ℝ), (-1 : ℝ)) := by
  intro h
  unfold IsLocalMin IsMinFilter at h
  let q : ℕ → ℝ × ℝ := fun n => ((1 : ℝ) / ((n : ℝ) + 2), (-1 : ℝ))
  have hq : Tendsto q atTop (𝓝 ((0 : ℝ), (-1 : ℝ))) := by
    simpa [q] using tendsto_one_div_add_two.prodMk_nhds
      (tendsto_const_nhds (x := (-1 : ℝ)))
  have hev : ∀ᶠ n : ℕ in atTop,
      f2_4 ((0 : ℝ), (-1 : ℝ)) ≤ f2_4 (q n) := hq.eventually h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hN' := hN N le_rfl
  obtain ⟨ht0, ht1⟩ := one_div_add_two_mem_Ioo N
  have hval : f2_4 (q N) = 2 * ((1 : ℝ) / ((N : ℝ) + 2)) ^ 4 -
      2 * ((1 : ℝ) / ((N : ℝ) + 2)) ^ 2 - 1 := by
    simp [q, f2_4]
    ring
  have hfp : f2_4 ((0 : ℝ), (-1 : ℝ)) = -1 := by
    norm_num [f2_4]
  have hlt : f2_4 (q N) < f2_4 ((0 : ℝ), (-1 : ℝ)) := by
    rw [hval, hfp]
    have hsq : ((1 : ℝ) / ((N : ℝ) + 2)) ^ 2 < 1 := by
      nlinarith [ht0, ht1]
    have hpos : 0 < ((1 : ℝ) / ((N : ℝ) + 2)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((1 : ℝ) / ((N : ℝ) + 2)) ^ 2)]
  linarith

private lemma not_isLocalMax_f2_4 :
    ¬ IsLocalMax f2_4 ((0 : ℝ), (-1 : ℝ)) := by
  intro h
  unfold IsLocalMax IsMaxFilter at h
  let q : ℕ → ℝ × ℝ := fun n => ((0 : ℝ), -1 + (1 : ℝ) / ((n : ℝ) + 2))
  have hq : Tendsto q atTop (𝓝 ((0 : ℝ), (-1 : ℝ))) := by
    have h1 : Tendsto (fun n : ℕ => -1 + (1 : ℝ) / ((n : ℝ) + 2)) atTop
        (𝓝 (-1 + (0 : ℝ))) :=
      tendsto_const_nhds.add tendsto_one_div_add_two
    simpa [q] using (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds h1
  have hev : ∀ᶠ n : ℕ in atTop,
      f2_4 (q n) ≤ f2_4 ((0 : ℝ), (-1 : ℝ)) := hq.eventually h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hN' := hN N le_rfl
  set t : ℝ := (1 : ℝ) / ((N : ℝ) + 2) with htdef
  obtain ⟨ht0, ht1⟩ := one_div_add_two_mem_Ioo N
  have hval : f2_4 (q N) - f2_4 ((0 : ℝ), (-1 : ℝ)) = (t * (2 - t)) ^ 2 := by
    simp [q, f2_4, htdef]
    ring
  have hpos : 0 < (t * (2 - t)) ^ 2 := by
    have h2t : 0 < 2 - t := by linarith
    positivity
  have hfp : f2_4 ((0 : ℝ), (-1 : ℝ)) = -1 := by
    norm_num [f2_4]
  have hgt : f2_4 ((0 : ℝ), (-1 : ℝ)) < f2_4 (q N) := by
    rw [← sub_pos, hval]
    exact hpos
  linarith

private lemma fderiv_f2_4_zero_eq_zero :
    fderiv ℝ f2_4 ((0 : ℝ), (0 : ℝ)) = 0 := by
  rw [(hasFDerivAt_f2_4 ((0 : ℝ), (0 : ℝ))).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp

private lemma fderiv_f2_4_pos_one_eq_zero :
    fderiv ℝ f2_4 ((0 : ℝ), (1 : ℝ)) = 0 := by
  rw [(hasFDerivAt_f2_4 ((0 : ℝ), (1 : ℝ))).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp

private lemma isLocalMax_f2_4_zero :
    IsLocalMax f2_4 ((0 : ℝ), (0 : ℝ)) := by
  unfold IsLocalMax IsMaxFilter
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) zero_lt_one) ?_
  intro p hp
  have hp' : max |p.1| |p.2| < 1 := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hp
  have hx : |p.1| < 1 := lt_of_le_of_lt (le_max_left _ _) hp'
  have hy : |p.2| < 1 := lt_of_le_of_lt (le_max_right _ _) hp'
  have hx2 : p.1 ^ 2 < 1 := by
    have : |p.1| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hx)
    simpa [sq_abs] using this
  have hy2 : p.2 ^ 2 < 1 := by
    have : |p.2| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hy)
    simpa [sq_abs] using this
  have hval : f2_4 p = 2 * p.1 ^ 2 * (p.1 ^ 2 - 1) + p.2 ^ 2 * (p.2 ^ 2 - 2) := by
    unfold f2_4
    ring
  have hf0 : f2_4 ((0 : ℝ), (0 : ℝ)) = 0 := by norm_num [f2_4]
  rw [hval, hf0]
  nlinarith [sq_nonneg p.1, sq_nonneg p.2, hx2, hy2]

private lemma not_isLocalMin_f2_4_zero :
    ¬ IsLocalMin f2_4 ((0 : ℝ), (0 : ℝ)) := by
  intro h
  unfold IsLocalMin IsMinFilter at h
  let q : ℕ → ℝ × ℝ := fun n => ((1 : ℝ) / ((n : ℝ) + 2), (0 : ℝ))
  have hq : Tendsto q atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    simpa [q] using tendsto_one_div_add_two.prodMk_nhds
      (tendsto_const_nhds (x := (0 : ℝ)))
  have hev : ∀ᶠ n : ℕ in atTop,
      f2_4 ((0 : ℝ), (0 : ℝ)) ≤ f2_4 (q n) := hq.eventually h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hN' := hN N le_rfl
  obtain ⟨ht0, ht1⟩ := one_div_add_two_mem_Ioo N
  have hval : f2_4 (q N) = 2 * ((1 : ℝ) / ((N : ℝ) + 2)) ^ 4 -
      2 * ((1 : ℝ) / ((N : ℝ) + 2)) ^ 2 := by
    simp [q, f2_4]
  have hf0 : f2_4 ((0 : ℝ), (0 : ℝ)) = 0 := by norm_num [f2_4]
  have hsq : ((1 : ℝ) / ((N : ℝ) + 2)) ^ 2 < 1 := by nlinarith [ht0, ht1]
  have hpos : 0 < ((1 : ℝ) / ((N : ℝ) + 2)) ^ 2 := by positivity
  nlinarith [hN', hval, hf0, hsq, hpos]

private lemma not_isLocalMin_f2_4_pos_one :
    ¬ IsLocalMin f2_4 ((0 : ℝ), (1 : ℝ)) := by
  intro h
  unfold IsLocalMin IsMinFilter at h
  let q : ℕ → ℝ × ℝ := fun n => ((1 : ℝ) / ((n : ℝ) + 2), (1 : ℝ))
  have hq : Tendsto q atTop (𝓝 ((0 : ℝ), (1 : ℝ))) := by
    simpa [q] using tendsto_one_div_add_two.prodMk_nhds
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hev : ∀ᶠ n : ℕ in atTop,
      f2_4 ((0 : ℝ), (1 : ℝ)) ≤ f2_4 (q n) := hq.eventually h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hN' := hN N le_rfl
  obtain ⟨ht0, ht1⟩ := one_div_add_two_mem_Ioo N
  have hval : f2_4 (q N) = 2 * ((1 : ℝ) / ((N : ℝ) + 2)) ^ 4 -
      2 * ((1 : ℝ) / ((N : ℝ) + 2)) ^ 2 - 1 := by
    simp [q, f2_4]
    ring
  have hfp : f2_4 ((0 : ℝ), (1 : ℝ)) = -1 := by norm_num [f2_4]
  have hsq : ((1 : ℝ) / ((N : ℝ) + 2)) ^ 2 < 1 := by nlinarith [ht0, ht1]
  have hpos : 0 < ((1 : ℝ) / ((N : ℝ) + 2)) ^ 2 := by positivity
  nlinarith [hN', hval, hfp, hsq, hpos]

private lemma not_isLocalMax_f2_4_pos_one :
    ¬ IsLocalMax f2_4 ((0 : ℝ), (1 : ℝ)) := by
  intro h
  unfold IsLocalMax IsMaxFilter at h
  let q : ℕ → ℝ × ℝ := fun n => ((0 : ℝ), 1 - (1 : ℝ) / ((n : ℝ) + 2))
  have hq : Tendsto q atTop (𝓝 ((0 : ℝ), (1 : ℝ))) := by
    have h1 : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop
        (𝓝 (1 - (0 : ℝ))) :=
      tendsto_const_nhds.sub tendsto_one_div_add_two
    simpa [q] using (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds h1
  have hev : ∀ᶠ n : ℕ in atTop,
      f2_4 (q n) ≤ f2_4 ((0 : ℝ), (1 : ℝ)) := hq.eventually h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hN' := hN N le_rfl
  set t : ℝ := (1 : ℝ) / ((N : ℝ) + 2) with htdef
  obtain ⟨ht0, ht1⟩ := one_div_add_two_mem_Ioo N
  have hval : f2_4 (q N) - f2_4 ((0 : ℝ), (1 : ℝ)) = (t * (2 - t)) ^ 2 := by
    simp [q, f2_4, htdef]
    ring
  have hpos : 0 < (t * (2 - t)) ^ 2 := by
    have h2t : 0 < 2 - t := by linarith
    positivity
  linarith

theorem p2_4 : p2_4_stmt := by
  unfold p2_4_stmt
  refine ⟨?_, ⟨isLocalMax_f2_4_zero, not_isLocalMin_f2_4_zero⟩, ?_,
    ⟨((0 : ℝ), (0 : ℝ)), fderiv_f2_4_zero_eq_zero, isLocalMax_f2_4_zero⟩⟩
  · unfold IsSaddlePoint
    refine ⟨(hasFDerivAt_f2_4 ((0 : ℝ), (-1 : ℝ))).differentiableAt,
      fderiv_f2_4_eq_zero, not_isLocalMin_f2_4, not_isLocalMax_f2_4⟩
  · unfold IsSaddlePoint
    refine ⟨(hasFDerivAt_f2_4 ((0 : ℝ), (1 : ℝ))).differentiableAt,
      fderiv_f2_4_pos_one_eq_zero, not_isLocalMin_f2_4_pos_one,
      not_isLocalMax_f2_4_pos_one⟩

end

end awesome_exams.ma127.final.y2019_spring.p2_4
