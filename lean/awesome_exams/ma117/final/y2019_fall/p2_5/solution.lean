module

public import awesome_exams.ma117.final.y2019_fall.p2_5.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p2_5

open MeasureTheory Filter
open scoped Topology

public section

theorem p2_5 : p2_5_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f a hf ha
    let g : ℝ → ℝ := fun t => t * f (t ^ 2)
    have hg_cont : Continuous g := by
      dsimp [g]
      exact continuous_id.mul (hf.comp (continuous_id.pow 2))
    have hg_odd : Function.Odd g := by
      intro t
      dsimp [g]
      rw [neg_sq]
      ring
    let H : ℝ → ℝ := innerC f a
    have hH_deriv_at : ∀ u : ℝ, HasDerivAt H (g u) u := by
      intro u
      have h : HasDerivAt (fun v : ℝ => ∫ t in a..v, g t) (g u) u :=
        intervalIntegral.integral_hasDerivAt_right
          (hg_cont.intervalIntegrable a u)
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 u))
          hg_cont.continuousAt
      convert h using 1
      funext v
      simp [H, innerC, g]
    have hE_deriv_at : ∀ u : ℝ,
        HasDerivAt (fun v : ℝ => H (-v) - H v) 0 u := by
      intro u
      have hneg : HasDerivAt (fun v : ℝ => -v) (-1) u := hasDerivAt_neg u
      have hHn : HasDerivAt (fun v : ℝ => H (-v)) (-g (-u)) u := by
        have hcomp := (hH_deriv_at (-u)).comp u hneg
        convert hcomp using 1
        · funext v
          rfl
        · ring
      have hsub := hHn.sub (hH_deriv_at u)
      have hz : -g (-u) - g u = 0 := by
        rw [hg_odd u]
        ring
      convert hsub using 1
      exact hz.symm
    have hE_diff : Differentiable ℝ (fun v : ℝ => H (-v) - H v) :=
      fun u => (hE_deriv_at u).differentiableAt
    have hH_even : ∀ u : ℝ, H (-u) = H u := by
      intro u
      have h := is_const_of_deriv_eq_zero hE_diff (fun u => (hE_deriv_at u).deriv) u 0
      simp at h
      linarith
    have hH_diff : Differentiable ℝ H := fun u => (hH_deriv_at u).differentiableAt
    have hH_cont : Continuous H := hH_diff.continuous
    have hF_deriv_at : ∀ x : ℝ, HasDerivAt (choiceC f a) (H x) x := by
      intro x
      have h : HasDerivAt (fun v : ℝ => ∫ u in (0 : ℝ)..v, H u) (H x) x :=
        intervalIntegral.integral_hasDerivAt_right
          (hH_cont.intervalIntegrable (0 : ℝ) x)
          (hH_cont.stronglyMeasurableAtFilter volume (𝓝 x))
          hH_cont.continuousAt
      convert h using 1
      funext v
      simp [choiceC, H]
    have hO_deriv_at : ∀ x : ℝ,
        HasDerivAt (fun v : ℝ => choiceC f a (-v) + choiceC f a v) 0 x := by
      intro x
      have hneg : HasDerivAt (fun v : ℝ => -v) (-1) x := hasDerivAt_neg x
      have h1 : HasDerivAt (fun v : ℝ => choiceC f a (-v)) (-H (-x)) x := by
        have hcomp := (hF_deriv_at (-x)).comp x hneg
        convert hcomp using 1
        · funext v
          rfl
        · ring
      have hsum := h1.add (hF_deriv_at x)
      convert hsum using 1
      rw [hH_even x]
      ring
    have hO_diff : Differentiable ℝ
        (fun v : ℝ => choiceC f a (-v) + choiceC f a v) :=
      fun u => (hO_deriv_at u).differentiableAt
    intro x
    have hconst := is_const_of_deriv_eq_zero hO_diff
      (fun u => (hO_deriv_at u).deriv) x 0
    have hO0 : choiceC f a (-(0 : ℝ)) + choiceC f a 0 = 0 := by
      simp [choiceC]
    rw [hO0] at hconst
    linarith
  · intro hA
    have hodd := hA (fun _ => (1 : ℝ)) 1 continuous_const one_ne_zero
    have hzero : choiceA (fun _ => (1 : ℝ)) 1 0 = 0 := by
      have h0 := hodd 0
      simp only [neg_zero] at h0
      linarith
    have hinner : ∀ u : ℝ, innerA (fun _ => (1 : ℝ)) u = u ^ 2 / 2 := by
      intro u
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        intro t _
        have h := (hasDerivAt_pow 2 t).div_const 2
        convert h using 1
        ring
      have hint : IntervalIntegrable (fun t : ℝ => t) volume (0 : ℝ) u :=
        continuous_id.intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simp only [innerA, mul_one]
      rw [hftc]
      ring
    have hval : choiceA (fun _ => (1 : ℝ)) 1 0 = -1 / 6 := by
      simp only [choiceA, hinner]
      have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) 0,
          HasDerivAt (fun s : ℝ => s ^ 3 / 6) (u ^ 2 / 2) u := by
        intro u _
        have h := (hasDerivAt_pow 3 u).div_const 6
        convert h using 1
        ring
      have hint : IntervalIntegrable (fun u : ℝ => u ^ 2 / 2) volume (1 : ℝ) 0 :=
        ((continuous_id.pow 2).div_const 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      norm_num
    linarith
  · intro hB
    have hodd := hB (fun _ => (1 : ℝ)) 1 continuous_const one_ne_zero
    have hinner : ∀ u : ℝ, innerB (fun _ => (1 : ℝ)) 1 u = u - 1 := by
      intro u
      simp [innerB, intervalIntegral.integral_const]
    have hchoice : ∀ x : ℝ, choiceB (fun _ => (1 : ℝ)) 1 x = x ^ 2 / 2 - x := by
      intro x
      simp only [choiceB, hinner]
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun s : ℝ => s ^ 2 / 2 - s) (u - 1) u := by
        intro u _
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) u u := by
          have h := (hasDerivAt_pow 2 u).div_const 2
          convert h using 1
          ring
        exact h1.sub (hasDerivAt_id u)
      have hint : IntervalIntegrable (fun u : ℝ => u - 1) volume (0 : ℝ) x :=
        (continuous_id.sub continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      ring
    have h1 := hodd 1
    rw [hchoice (-1), hchoice 1] at h1
    norm_num at h1
  · intro hD
    have hodd := hD (fun _ => (1 : ℝ)) 1 continuous_const one_ne_zero
    have hzero : choiceD (fun _ => (1 : ℝ)) 1 0 = 0 := by
      have h0 := hodd 0
      simp only [neg_zero] at h0
      linarith
    have hinner : ∀ u : ℝ, innerD (fun _ => (1 : ℝ)) u = u := by
      intro u
      simp [innerD, intervalIntegral.integral_const]
    have hval : choiceD (fun _ => (1 : ℝ)) 1 0 = -1 / 2 := by
      simp only [choiceD, hinner]
      have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) 0, HasDerivAt (fun s : ℝ => s ^ 2 / 2) u u := by
        intro u _
        have h := (hasDerivAt_pow 2 u).div_const 2
        convert h using 1
        ring
      have hint : IntervalIntegrable (fun u : ℝ => u) volume (1 : ℝ) 0 :=
        continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      norm_num
    linarith

end

end awesome_exams.ma117.final.y2019_fall.p2_5
