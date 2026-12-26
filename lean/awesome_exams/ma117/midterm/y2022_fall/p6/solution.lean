module

public import awesome_exams.ma117.midterm.y2022_fall.p6.statement
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p6

open Filter Topology MeasureTheory

public section

private lemma forward_direction (a b : ℝ) (hc : ContinuousAt (f6 a b) 1) :
    a = 3 ∧ b = -1 := by
  have hf1 : f6 a b 1 = a := by simp [f6]
  have hT : Tendsto (f6 a b) (𝓝 (1 : ℝ)) (𝓝 a) := by
    simpa [hf1] using hc.tendsto
  have hTR : Tendsto (f6 a b) (𝓝[>] (1 : ℝ)) (𝓝 a) :=
    hT.mono_left (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
  have hlin : Tendsto (fun x : ℝ => x - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.sub_const (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
  have hprod0 : Tendsto (fun x : ℝ => (x - 1) * f6 a b x) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa using hlin.mul hTR
  have heq : (fun x : ℝ => (x - 1) * f6 a b x) =ᶠ[𝓝[>] (1 : ℝ)]
      fun x : ℝ => 2 * x ^ 2 - x + b := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : 1 < x := hx
    have hxne : x - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx1)
    simp only [f6, ite_eq_left hx1]
    field_simp [hxne]
  have hcont_poly : Continuous (fun x : ℝ => 2 * x ^ 2 - x + b) := by fun_prop
  have hpoly : Tendsto (fun x : ℝ => 2 * x ^ 2 - x + b) (𝓝[>] (1 : ℝ))
      (𝓝 (2 * (1 : ℝ) ^ 2 - 1 + b)) :=
    (hcont_poly.continuousAt (x := (1 : ℝ)).tendsto).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
  have hprod_poly : Tendsto (fun x : ℝ => (x - 1) * f6 a b x) (𝓝[>] (1 : ℝ))
      (𝓝 (2 * (1 : ℝ) ^ 2 - 1 + b)) :=
    Tendsto.congr' heq.symm hpoly
  have hbval : 2 * (1 : ℝ) ^ 2 - 1 + b = 0 := tendsto_nhds_unique hprod_poly hprod0
  have hb : b = -1 := by
    norm_num at hbval
    linarith
  have hf2 : (fun x : ℝ => f6 a b x) =ᶠ[𝓝[>] (1 : ℝ)] fun x : ℝ => 2 * x + 1 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : 1 < x := hx
    have hxne : x - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx1)
    simp only [f6, ite_eq_left hx1, hb]
    field_simp [hxne]
    ring
  have hcont_lin : Continuous (fun x : ℝ => 2 * x + 1) := by fun_prop
  have hpoly2 : Tendsto (fun x : ℝ => 2 * x + 1) (𝓝[>] (1 : ℝ)) (𝓝 3) := by
    have h := (hcont_lin.continuousAt (x := (1 : ℝ)).tendsto).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
    norm_num at h
    exact h
  have hTR2 : Tendsto (f6 a b) (𝓝[>] (1 : ℝ)) (𝓝 3) :=
    Tendsto.congr' hf2.symm hpoly2
  exact ⟨tendsto_nhds_unique hTR hTR2, hb⟩

private lemma backward_direction : ContinuousAt (f6 3 (-1)) (1 : ℝ) := by
  have hf1 : f6 3 (-1) 1 = 3 := by norm_num [f6]
  have hbound : ∀ x : ℝ, |f6 3 (-1) x - 3| ≤ 2 * |x - 1| := by
    intro x
    by_cases hx : 1 < x
    · have hxne : x - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
      have hval : f6 3 (-1) x = 2 * x + 1 := by
        simp only [f6, ite_eq_left hx]
        field_simp [hxne]
        ring
      rw [hval]
      have hx1 : 0 ≤ x - 1 := by linarith
      rw [show 2 * x + 1 - 3 = 2 * (x - 1) by ring,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (x - 1)),
        abs_of_nonneg hx1]
    · have hval : f6 3 (-1) x = 3 := by
        simp only [f6, ite_eq_right hx]
      rw [hval]
      simp only [sub_self, abs_zero]
      positivity
  have hcont_abs : Continuous (fun x : ℝ => 2 * |x - 1|) := by fun_prop
  have hupper : Tendsto (fun x : ℝ => 2 * |x - 1|) (𝓝 (1 : ℝ)) (𝓝 0) := by
    have h := hcont_abs.continuousAt (x := (1 : ℝ)).tendsto
    norm_num at h
    exact h
  have habs : Tendsto (fun x : ℝ => |f6 3 (-1) x - 3|) (𝓝 (1 : ℝ)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun x => abs_nonneg _) hbound
  have hT : Tendsto (f6 3 (-1)) (𝓝 (1 : ℝ)) (𝓝 3) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using habs
  rw [ContinuousAt, hf1]
  exact hT

theorem p6 : p6_stmt := by
  unfold p6_stmt
  intro a b
  constructor
  · exact forward_direction a b
  · rintro ⟨rfl, rfl⟩
    exact backward_direction

end

end awesome_exams.ma117.midterm.y2022_fall.p6
