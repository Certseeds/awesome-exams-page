module

public import awesome_exams.ma102a.midterm.y2021_spring.p6.statement

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2021_spring.p6

open Filter Topology

public section

private lemma f_eq_div {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    f p = p.1 ^ 3 / (p.1 ^ 2 + p.2 ^ 2) := by
  simp [f, hp]

private lemma f_zero : f (0, 0) = 0 := by simp [f]

theorem p6_1 : p6_1_stmt := by
  intro v hv
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have hne : (t * v.1, t * v.2) ≠ (0, 0) := by
    intro h
    have hfst : t * v.1 = 0 := congrArg Prod.fst h
    have hsnd : t * v.2 = 0 := congrArg Prod.snd h
    rcases mul_eq_zero.mp hfst with h1 | h1
    · exact ht' h1
    · have hv1 : v.1 = 0 := h1
      rcases mul_eq_zero.mp hsnd with h2 | h2
      · exact ht' h2
      · rw [hv1, h2] at hv
        norm_num at hv
  rw [f_eq_div hne, f_zero, sub_zero]
  have hden : (t * v.1) ^ 2 + (t * v.2) ^ 2 = t ^ 2 := by
    have h : (t * v.1) ^ 2 + (t * v.2) ^ 2 = t ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by ring
    rw [h, hv, mul_one]
  rw [hden]
  field_simp

private lemma p6_slope_limit (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) (hL : HasFDerivAt f L (0, 0)) :
    Tendsto (fun t : ℝ => (f (t • v) - f (0, 0)) / t) (𝓝[≠] (0 : ℝ)) (𝓝 (L v)) := by
  have hpath : HasDerivAt (fun t : ℝ => t • v) v (0 : ℝ) := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hL0 : HasFDerivAt f L ((fun t : ℝ => t • v) 0) := by
    simpa only [Prod.mk_zero_zero, zero_smul] using hL
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • v) (0 : ℝ) hL0 hpath
  have hslope := hcomp.tendsto_slope_zero
  simpa [Function.comp_def, Prod.mk_zero_zero, div_eq_inv_mul] using hslope

private lemma p6_L_eq (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) (c : ℝ)
    (hL : HasFDerivAt f L (0, 0))
    (hconst : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), (f (t • v) - f (0, 0)) / t = c) : L v = c := by
  have h1 := p6_slope_limit L v hL
  have hEq : (fun t : ℝ => (f (t • v) - f (0, 0)) / t) =ᶠ[𝓝[≠] (0 : ℝ)] (fun _ => c) := by
    filter_upwards [hconst] with t ht using ht
  have h2 : Tendsto (fun t : ℝ => (f (t • v) - f (0, 0)) / t) (𝓝[≠] (0 : ℝ)) (𝓝 c) :=
    Filter.Tendsto.congr' hEq.symm tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

theorem p6_2 : p6_2_stmt := by
  intro hdiff
  have hL : HasFDerivAt f (fderiv ℝ f (0, 0)) (0, 0) := hdiff.hasFDerivAt
  set L := fderiv ℝ f (0, 0) with hLdef
  have h10 : L (1, 0) = 1 := by
    apply p6_L_eq L (1, 0) 1 hL
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have hpt : t • ((1, 0) : ℝ × ℝ) = (t, 0) := by ext <;> simp
    rw [hpt]
    have hne : ((t, 0) : ℝ × ℝ) ≠ (0, 0) := by
      intro h
      exact ht' (congrArg Prod.fst h)
    rw [f_eq_div hne, f_zero, sub_zero]
    field_simp
    ring
  have h01 : L (0, 1) = 0 := by
    apply p6_L_eq L (0, 1) 0 hL
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have hpt' : t • ((0, 1) : ℝ × ℝ) = (0, t) := by ext <;> simp
    rw [hpt']
    have hne : ((0, t) : ℝ × ℝ) ≠ (0, 0) := by
      intro h
      exact ht' (congrArg Prod.snd h)
    rw [f_eq_div hne, f_zero, sub_zero]
    norm_num
  have h11 : L (1, 1) = 1 / 2 := by
    apply p6_L_eq L (1, 1) (1 / 2) hL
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
  norm_num at hadd h11
  linarith

theorem p6 : p6_stmt := ⟨p6_1, p6_2⟩

end

end awesome_exams.ma102a.midterm.y2021_spring.p6
