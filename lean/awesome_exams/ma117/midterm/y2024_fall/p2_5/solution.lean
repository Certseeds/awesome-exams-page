module

public import awesome_exams.ma117.midterm.y2024_fall.p2_5.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Order
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p2_5

open Filter Topology

public section

theorem p2_5 : p2_5_stmt := by
  intro f hdiff hlim
  have hMVT : ∀ x : ℝ, 0 < x →
      ∃ c ∈ Set.Ioo x (x + 10), deriv f c = (f (x + 10) - f x) / ((x + 10) - x) := by
    intro x hx
    have hcont : ContinuousOn f (Set.Icc x (x + 10)) := by
      intro y hy
      have hypos : 0 < y := lt_of_lt_of_le hx hy.1
      exact (hdiff y hypos).continuousAt.continuousWithinAt
    have hdiffOn : DifferentiableOn ℝ f (Set.Ioo x (x + 10)) := by
      intro y hy
      have hypos : 0 < y := lt_trans hx hy.1
      exact (hdiff y hypos).differentiableWithinAt
    exact exists_deriv_eq_slope f (by linarith : x < x + 10) hcont hdiffOn
  let c : ℝ → ℝ := fun x => if hx : 0 < x then
    Classical.choose (hMVT x hx) else 0
  have hc_mem : ∀ x : ℝ, 0 < x → c x ∈ Set.Ioo x (x + 10) := by
    intro x hx
    dsimp [c]
    rw [dite_eq_left hx]
    exact (Classical.choose_spec (hMVT x hx)).1
  have hc_eq : ∀ x : ℝ, 0 < x → f (x + 10) - f x = 10 * deriv f (c x) := by
    intro x hx
    have hspec : deriv f (c x) = (f (x + 10) - f x) / ((x + 10) - x) := by
      dsimp [c]
      rw [dite_eq_left hx]
      exact (Classical.choose_spec (hMVT x hx)).2
    rw [hspec, show (x + 10) - x = (10 : ℝ) by ring]
    field_simp
  have hc_ge : (fun x : ℝ => x) ≤ᶠ[atTop] c := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact le_of_lt (hc_mem x hx).1
  have hc_tendsto : Tendsto c atTop atTop :=
    Filter.tendsto_atTop_mono' atTop hc_ge tendsto_id
  have hmodel : Tendsto (fun x : ℝ => 10 * deriv f (c x)) atTop (𝓝 (100 : ℝ)) := by
    have hcomp : Tendsto (fun x : ℝ => deriv f (c x)) atTop (𝓝 (10 : ℝ)) :=
      hlim.comp hc_tendsto
    have hmul := hcomp.const_mul (10 : ℝ)
    convert hmul using 1
    norm_num
  have hev : (fun x : ℝ => f (x + 10) - f x) =ᶠ[atTop]
      fun x : ℝ => 10 * deriv f (c x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact hc_eq x hx
  exact Filter.Tendsto.congr' hev.symm hmodel

end

end awesome_exams.ma117.midterm.y2024_fall.p2_5
