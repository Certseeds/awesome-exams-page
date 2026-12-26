module

public import awesome_exams.ma102a.midterm.y2023_spring.p7.statement

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p7

open Filter Topology

public section

private lemma f_origin : f (0, 0) = 0 := by simp [f]

private lemma f_of_ne {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    f p = p.1 ^ 3 * p.2 / (p.1 ^ 6 + p.2 ^ 2) := by
  simp [f, hp]

private lemma p7_dir_proof : p7_dir_stmt := by
  intro u hu
  rw [hasDerivAt_iff_tendsto_slope]
  by_cases hu2 : u.2 = 0
  · have hu1 : u.1 ≠ 0 := by
      intro h
      apply hu
      exact Prod.ext h hu2
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have hne : (t * u.1, t * u.2) ≠ (0, 0) := by
      intro h
      have h1 : t * u.1 = 0 := congrArg Prod.fst h
      exact ht' ((mul_eq_zero.mp h1).resolve_right hu1)
    have hf : f (t * u.1, t * u.2) = 0 := by
      rw [f_of_ne hne]
      simp [hu2]
    simp [slope_def_field, hf, f_origin]
  · have hlim : Filter.Tendsto
        (fun t : ℝ => t * u.1 ^ 3 * u.2 / (t ^ 4 * u.1 ^ 6 + u.2 ^ 2))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt
          (fun t : ℝ => t * u.1 ^ 3 * u.2 / (t ^ 4 * u.1 ^ 6 + u.2 ^ 2)) 0 := by
        apply ContinuousAt.div
        · fun_prop
        · fun_prop
        · simp [hu2]
      have h0 : Filter.Tendsto
          (fun t : ℝ => t * u.1 ^ 3 * u.2 / (t ^ 4 * u.1 ^ 6 + u.2 ^ 2))
          (𝓝[≠] (0 : ℝ)) (𝓝 (0 * u.1 ^ 3 * u.2 / (0 ^ 4 * u.1 ^ 6 + u.2 ^ 2))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    refine Filter.Tendsto.congr' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have hne : (t * u.1, t * u.2) ≠ (0, 0) := by
      intro h
      have h2 : t * u.2 = 0 := congrArg Prod.snd h
      exact hu2 ((mul_eq_zero.mp h2).resolve_left ht')
    have hden' : (t * u.1) ^ 6 + (t * u.2) ^ 2 ≠ 0 := by
      have hpos : 0 < (t * u.1) ^ 6 + (t * u.2) ^ 2 := by
        apply add_pos_of_nonneg_of_pos
        · positivity
        · exact sq_pos_of_ne_zero (mul_ne_zero ht' hu2)
      exact ne_of_gt hpos
    have hden2 : t ^ 4 * u.1 ^ 6 + u.2 ^ 2 ≠ 0 := by
      have hpos : 0 < t ^ 4 * u.1 ^ 6 + u.2 ^ 2 := by
        apply add_pos_of_nonneg_of_pos
        · positivity
        · exact sq_pos_of_ne_zero hu2
      exact ne_of_gt hpos
    simp only [slope_def_field, zero_mul, f_origin, f_of_ne hne, sub_zero]
    field_simp [ht', hden', hden2]

theorem p7_dir : p7_dir_stmt := p7_dir_proof

theorem p7_not_cont : p7_not_cont_stmt := by
  intro hcont
  have hg : ContinuousAt (fun x : ℝ => (x, x ^ 3)) 0 := by fun_prop
  have hg0 : Filter.Tendsto (fun x : ℝ => (x, x ^ 3)) (𝓝 (0 : ℝ)) (𝓝 (0, 0)) := by
    simpa using hg.tendsto
  have h0 : Filter.Tendsto (fun x : ℝ => f (x, x ^ 3)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h := hcont.tendsto.comp hg0
    simpa [Function.comp_def, f_origin] using h
  have h0' : Filter.Tendsto (fun x : ℝ => f (x, x ^ 3)) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    h0.mono_left nhdsWithin_le_nhds
  have heq : Filter.EventuallyEq (𝓝[≠] (0 : ℝ))
      (fun x : ℝ => f (x, x ^ 3)) (fun _ => (1 / 2 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    have hne : (x, x ^ 3) ≠ (0, 0) := by
      intro h
      exact hx' (congrArg Prod.fst h)
    have hden : x ^ 6 + (x ^ 3) ^ 2 ≠ 0 := by
      have h2 : x ^ 6 + (x ^ 3) ^ 2 = 2 * x ^ 6 := by ring
      rw [h2]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hx')
    rw [f_of_ne hne, div_eq_iff hden]
    ring
  have h1 : Filter.Tendsto (fun x : ℝ => f (x, x ^ 3)) (𝓝[≠] (0 : ℝ))
      (𝓝 (1 / 2 : ℝ)) :=
    Filter.Tendsto.congr' heq.symm tendsto_const_nhds
  have heq0 : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique h1 h0'
  norm_num at heq0

set_option linter.dupNamespace false in
theorem p7 : p7_stmt := ⟨p7_dir, p7_not_cont⟩

end

end awesome_exams.ma102a.midterm.y2023_spring.p7
