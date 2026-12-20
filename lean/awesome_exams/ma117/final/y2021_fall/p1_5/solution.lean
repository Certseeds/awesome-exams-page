module

public import awesome_exams.ma117.final.y2021_fall.p1_5.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p1_5

open MeasureTheory Filter
open scoped Topology

public section

private lemma integrand_cont : Continuous integrand1_5 := by
  have hden : ∀ t : ℝ, 1 + t ^ 8 ≠ 0 := by
    intro t
    positivity
  unfold integrand1_5
  exact continuous_const.div
    (continuous_const.add (by fun_prop : Continuous fun t : ℝ => t ^ 8)) hden

private lemma f1_5_hasDeriv (x : ℝ) :
    HasDerivAt f1_5 (5 - integrand1_5 x) x := by
  have hint : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, integrand1_5 t)
      (integrand1_5 x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (integrand_cont.intervalIntegrable 0 x)
      (integrand_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      integrand_cont.continuousAt
  have hlin : HasDerivAt (fun u : ℝ => 5 * u - 2) 5 x := by
    have h := (hasDerivAt_id x).const_mul 5
    have h2 := h.sub_const 2
    simpa using h2
  have h := hlin.sub hint
  unfold f1_5
  exact h

private lemma integrand_le_one (x : ℝ) : integrand1_5 x ≤ 1 := by
  unfold integrand1_5
  have hdenpos : 0 < 1 + x ^ 8 := by positivity
  rw [div_le_one hdenpos]
  have : 0 ≤ x ^ 8 := by positivity
  linarith

theorem p1_5 : p1_5_stmt := by
  unfold p1_5_stmt
  have hderiv : ∀ x : ℝ, HasDerivAt f1_5 (5 - integrand1_5 x) x := f1_5_hasDeriv
  have hderivpos : ∀ x : ℝ, 0 < 5 - integrand1_5 x := by
    intro x
    have := integrand_le_one x
    linarith
  have hmono : StrictMono f1_5 := strictMono_of_hasDerivAt_pos hderiv hderivpos
  have hcont : Continuous f1_5 := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hf0 : f1_5 0 = -2 := by
    unfold f1_5
    simp
  have hf1 : 0 < f1_5 1 := by
    unfold f1_5
    have hint_f : IntervalIntegrable integrand1_5 volume (0 : ℝ) 1 :=
      integrand_cont.intervalIntegrable 0 1
    have hint_1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (0 : ℝ) 1 :=
      intervalIntegrable_const
    have hle : (∫ t in (0 : ℝ)..1, integrand1_5 t) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint_f hint_1
      intro x _
      exact integrand_le_one x
    have hval : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
    linarith
  have himg : (0 : ℝ) ∈ f1_5 '' Set.Ioo (0 : ℝ) 1 :=
    intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn
      ⟨by rw [hf0]; norm_num, hf1⟩
  obtain ⟨x, hxmem, hxzero⟩ := himg
  refine ⟨x, ⟨hxmem.1, hxmem.2, hxzero⟩, ?_⟩
  intro y hy
  obtain ⟨hy0, hy1, hyzero⟩ := hy
  exact hmono.injective (by rw [hyzero, hxzero])

end

end awesome_exams.ma117.final.y2021_fall.p1_5
