module

public import awesome_exams.ma127.final.y2025_spring.p1_4.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p1_4

open Filter
open scoped Topology

public section

private lemma f14_axis (t : ℝ) : f14 (t, 0) = 0 := by
  unfold f14
  simp

theorem p1_4 : p1_4_stmt := by
  unfold p1_4_stmt
  rintro ⟨L, hL⟩
  let t : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htne : ∀ n, t n ≠ 0 := by
    intro n
    dsimp [t]
    positivity
  have ha : Tendsto (fun n : ℕ => (t n, (0 : ℝ))) atTop (𝓝[≠] ((0 : ℝ), (0 : ℝ))) := by
    have h0 : Tendsto (fun n : ℕ => (t n, (0 : ℝ))) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
      have h := ht.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using h
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
    filter_upwards with n
    simp [htne n]
  have hcomp1 : Tendsto (fun n : ℕ => f14 (t n, 0)) atTop (𝓝 L) := hL.comp ha
  have hfun1 : (fun n : ℕ => f14 (t n, 0)) = fun _ => (0 : ℝ) := by
    funext n
    exact f14_axis (t n)
  rw [hfun1] at hcomp1
  have hL0 : L = 0 :=
    tendsto_nhds_unique hcomp1 (tendsto_const_nhds (x := (0 : ℝ)))
  have ht2 : Tendsto (fun n : ℕ => t n ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have h := ht.pow 2
    simpa using h
  have hsq : Tendsto (fun n : ℕ => (t n, t n ^ 2)) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have h := ht.prodMk_nhds ht2
    simpa using h
  have hb : Tendsto (fun n : ℕ => (t n, t n ^ 2)) atTop (𝓝[≠] ((0 : ℝ), (0 : ℝ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsq ?_
    filter_upwards with n
    simp [htne n]
  have hcomp2 : Tendsto (fun n : ℕ => f14 (t n, t n ^ 2)) atTop (𝓝 L) := hL.comp hb
  have ht8_0 : Tendsto (fun n : ℕ => t n ^ 8) atTop (𝓝 (0 : ℝ)) := by
    have h := ht.pow 8
    simpa using h
  have ht8_within : Tendsto (fun n : ℕ => t n ^ 8) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht8_0 ?_
    filter_upwards with n
    exact pow_ne_zero 8 (htne n)
  have hsin : Tendsto (fun n : ℕ => Real.sin (t n ^ 8) / (t n ^ 8)) atTop (𝓝 (1 : ℝ)) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp ht8_within
  have hlim2 : Tendsto (fun n : ℕ => f14 (t n, t n ^ 2)) atTop (𝓝 (1 / 4 : ℝ)) := by
    have h := hsin.const_mul ((1 : ℝ) / 4)
    have hv : (fun n : ℕ => f14 (t n, t n ^ 2)) =
        fun n : ℕ => (1 / 4 : ℝ) * (Real.sin (t n ^ 8) / t n ^ 8) := by
      funext n
      unfold f14
      have h12 : (t n ^ 4) * (t n ^ 2) ^ 2 = t n ^ 8 := by ring
      have hden : (t n ^ 4 + (t n ^ 2) ^ 2) ^ 2 = 4 * t n ^ 8 := by ring
      rw [h12, hden]
      have ht8 : t n ^ 8 ≠ 0 := pow_ne_zero 8 (htne n)
      field_simp [ht8]
    rw [hv]
    simpa using h
  have hLquarter : L = 1 / 4 := tendsto_nhds_unique hcomp2 hlim2
  rw [hL0] at hLquarter
  norm_num at hLquarter

end

end awesome_exams.ma127.final.y2025_spring.p1_4
