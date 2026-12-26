module

public import awesome_exams.ma102a.midterm.y2024_spring.p8.statement

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2024_spring.p8

open Filter Topology

public section

private lemma f_eq_div {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    f p = p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2) := by
  simp [f, hp]

private lemma f_zero : f (0, 0) = 0 := by simp [f]

private lemma ne_origin_of_unit {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) {t : ℝ} (ht : t ≠ 0) :
    (t * u.1, t * u.2) ≠ (0, 0) := by
  intro h
  have hfst : t * u.1 = 0 := congrArg Prod.fst h
  have hsnd : t * u.2 = 0 := congrArg Prod.snd h
  rcases mul_eq_zero.mp hfst with h1 | h1
  · exact ht h1
  · have hu1 : u.1 = 0 := h1
    rcases mul_eq_zero.mp hsnd with h2 | h2
    · exact ht h2
    · have hu2 : u.2 = 0 := h2
      rw [hu1, hu2] at hu
      norm_num at hu

theorem p8_1 : p8_1_stmt := by
  intro u hu
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have hne : (t * u.1, t * u.2) ≠ (0, 0) := ne_origin_of_unit hu ht'
  rw [f_eq_div hne, f_zero, sub_zero]
  have hden : (t * u.1) ^ 2 + (t * u.2) ^ 2 = t ^ 2 := by
    have h : (t * u.1) ^ 2 + (t * u.2) ^ 2 = t ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
    rw [h, hu, mul_one]
  rw [hden]
  field_simp

private lemma slope_limit (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) (hL : HasFDerivAt f L (0, 0)) :
    Tendsto (fun t : ℝ => (f (t • v) - f (0, 0)) / t) (𝓝[≠] (0 : ℝ)) (𝓝 (L v)) := by
  have hpath : HasDerivAt (fun t : ℝ => t • v) v (0 : ℝ) := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hL0 : HasFDerivAt f L ((fun t : ℝ => t • v) 0) := by
    simpa only [Prod.mk_zero_zero, zero_smul] using hL
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • v) (0 : ℝ) hL0 hpath
  have hslope := hcomp.tendsto_slope_zero
  simpa [Function.comp_def, Prod.mk_zero_zero, div_eq_inv_mul] using hslope

private lemma L_eq (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) (c : ℝ)
    (hL : HasFDerivAt f L (0, 0))
    (hconst : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), (f (t • v) - f (0, 0)) / t = c) : L v = c := by
  have h1 := slope_limit L v hL
  have hEq : (fun t : ℝ => (f (t • v) - f (0, 0)) / t) =ᶠ[𝓝[≠] (0 : ℝ)] (fun _ => c) := by
    filter_upwards [hconst] with t ht using ht
  have h2 : Tendsto (fun t : ℝ => (f (t • v) - f (0, 0)) / t) (𝓝[≠] (0 : ℝ)) (𝓝 c) :=
    Filter.Tendsto.congr' hEq.symm tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

theorem p8_2 : p8_2_stmt := by
  intro hdiff
  have hL : HasFDerivAt f (fderiv ℝ f (0, 0)) (0, 0) := hdiff.hasFDerivAt
  set L := fderiv ℝ f (0, 0) with hLdef
  have h10 : L (1, 0) = 0 := by
    apply L_eq L (1, 0) 0 hL
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have hpt : t • ((1, 0) : ℝ × ℝ) = (t, 0) := by ext <;> simp
    rw [hpt]
    have hne : ((t, 0) : ℝ × ℝ) ≠ (0, 0) := by
      intro h
      exact ht' (congrArg Prod.fst h)
    rw [f_eq_div hne, f_zero, sub_zero]
    simp
  have h01 : L (0, 1) = 0 := by
    apply L_eq L (0, 1) 0 hL
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have hpt' : t • ((0, 1) : ℝ × ℝ) = (0, t) := by ext <;> simp
    rw [hpt']
    have hne : ((0, t) : ℝ × ℝ) ≠ (0, 0) := by
      intro h
      exact ht' (congrArg Prod.snd h)
    rw [f_eq_div hne, f_zero, sub_zero]
    simp
  have h11 : L (1, 1) = 1 / 2 := by
    apply L_eq L (1, 1) (1 / 2) hL
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have hpt : t • ((1, 1) : ℝ × ℝ) = (t, t) := by ext <;> simp
    rw [hpt]
    have hne : ((t, t) : ℝ × ℝ) ≠ (0, 0) := by
      intro h
      exact ht' (congrArg Prod.fst h)
    rw [f_eq_div hne, f_zero, sub_zero]
    field_simp
    ring
  have hadd : L (1, 1) = L (1, 0) + L (0, 1) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  rw [h10, h01, add_zero] at hadd
  linarith

theorem p8 : p8_stmt := ⟨p8_1, p8_2⟩

end

end awesome_exams.ma102a.midterm.y2024_spring.p8
