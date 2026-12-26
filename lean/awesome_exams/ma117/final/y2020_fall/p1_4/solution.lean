module

public import awesome_exams.ma117.final.y2020_fall.p1_4.statement

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p1_4

public section

private lemma not_optA : ¬ p1_4_optA := by
  intro hA
  have hdf : deriv (fun x : ℝ => x) = fun _ : ℝ => (1 : ℝ) := by
    funext x
    exact (hasDerivAt_id x).deriv
  have hlt := hA (fun x : ℝ => x) differentiable_id
    (by rw [hdf]; exact differentiable_const 1)
    (fun x _ => by rw [hdf]; norm_num)
    (1 / 2) ⟨by norm_num, by norm_num⟩
  unfold g1_4 at hlt
  norm_num at hlt

private lemma not_optB : ¬ p1_4_optB := by
  intro hB
  have hdf : deriv (fun x : ℝ => 1 - x) = fun _ : ℝ => (-1 : ℝ) := by
    funext x
    have h : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    exact h.deriv
  have hlt := hB (fun x : ℝ => 1 - x)
    ((differentiable_const (1 : ℝ)).sub differentiable_id)
    (by rw [hdf]; exact differentiable_const (-1))
    (fun x _ => by rw [hdf]; norm_num)
    (1 / 2) ⟨by norm_num, by norm_num⟩
  unfold g1_4 at hlt
  norm_num at hlt

private lemma not_optC : ¬ p1_4_optC := by
  intro hC
  have hdf : deriv (fun x : ℝ => x ^ 2) = fun x : ℝ => 2 * x := by
    funext x
    simp
  have hddf : deriv (deriv (fun x : ℝ => x ^ 2)) = fun _ : ℝ => (2 : ℝ) := by
    rw [hdf]
    funext x
    have h : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact h.deriv
  have hlt := hC (fun x : ℝ => x ^ 2)
    (differentiable_id.pow 2)
    (by rw [hdf]; exact (differentiable_const (2 : ℝ)).mul differentiable_id)
    (fun x _ => by rw [hddf]; norm_num)
    (1 / 2) ⟨by norm_num, by norm_num⟩
  unfold g1_4 at hlt
  norm_num at hlt

private lemma optD : p1_4_optD := by
  intro f hf hdf hneg x hx
  have hfcont : Continuous f := hf.continuous
  have hdcont : Continuous (deriv f) := hdf.continuous
  -- `deriv f` is strictly decreasing on `[0,1]`.
  have hanti : StrictAntiOn (deriv f) (Set.Icc (0 : ℝ) 1) := by
    intro a ha b hb hab
    have hcont : ContinuousOn (deriv f) (Set.Icc a b) := hdcont.continuousOn
    have hdiff : DifferentiableOn ℝ (deriv f) (Set.Ioo a b) := hdf.differentiableOn
    obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope (deriv f) hab hcont hdiff
    have hc01 : c ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 : (0 : ℝ) ≤ a := ha.1
      have h2 : b ≤ 1 := hb.2
      exact ⟨lt_of_le_of_lt h1 hc.1, lt_of_lt_of_le hc.2 h2⟩
    have hnegc : deriv (deriv f) c < 0 := hneg c hc01
    have hba : 0 < b - a := sub_pos.mpr hab
    have hprod : (deriv f b - deriv f a) = ((deriv f b - deriv f a) / (b - a)) * (b - a) := by
      field_simp [hba.ne']
    have hmulneg : ((deriv f b - deriv f a) / (b - a)) * (b - a) < 0 :=
      mul_neg_of_neg_of_pos (hceq ▸ hnegc) hba
    linarith
  -- Mean value theorem on `[0, x]` and on `[x, 1]`.
  have h0x : (0 : ℝ) < x := hx.1
  have hx1 : x < 1 := hx.2
  have hcont0 : ContinuousOn f (Set.Icc (0 : ℝ) x) := hfcont.continuousOn
  have hdiff0 : DifferentiableOn ℝ f (Set.Ioo (0 : ℝ) x) := hf.differentiableOn
  obtain ⟨c1, hc1, hc1eq⟩ := exists_deriv_eq_slope f h0x hcont0 hdiff0
  have hcont1 : ContinuousOn f (Set.Icc x (1 : ℝ)) := hfcont.continuousOn
  have hdiff1 : DifferentiableOn ℝ f (Set.Ioo x (1 : ℝ)) := hf.differentiableOn
  obtain ⟨c2, hc2, hc2eq⟩ := exists_deriv_eq_slope f hx1 hcont1 hdiff1
  have hc1mem : c1 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact le_of_lt hc1.1
    · exact le_trans (le_of_lt hc1.2) (le_of_lt hx1)
  have hc2mem : c2 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact le_trans (le_of_lt h0x) (le_of_lt hc2.1)
    · exact le_of_lt hc2.2
  have hc12 : c1 < c2 := lt_trans hc1.2 hc2.1
  have hdec : deriv f c2 < deriv f c1 := hanti hc1mem hc2mem hc12
  have hcmp : (f 1 - f x) / (1 - x) < (f x - f 0) / (x - 0) := by
    rw [← hc2eq, ← hc1eq]
    exact hdec
  have hcross : (f 1 - f x) * x < (f x - f 0) * (1 - x) := by
    have hpos : 0 < 1 - x := by linarith
    have h := hcmp
    field_simp [h0x.ne', hpos.ne'] at h
    linarith
  have hring : (f 1 - f x) * x - (f x - f 0) * (1 - x) =
      ((1 - x) * f 0 + x * f 1) - f x := by ring
  unfold g1_4
  linarith

theorem p1_4 : p1_4_stmt := ⟨not_optA, not_optB, not_optC, optD⟩

end

end awesome_exams.ma117.final.y2020_fall.p1_4
