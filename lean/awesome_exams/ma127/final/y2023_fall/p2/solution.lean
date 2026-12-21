module

public import awesome_exams.ma127.final.y2023_fall.p2.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open Filter
open scoped Topology

namespace awesome_exams.ma127.final.y2023_fall.p2

public section

private noncomputable def sincExt2 (s : ℝ) : ℝ :=
  if s = 0 then 1 else Real.sin s / s

private lemma continuousAt_sincExt2 : ContinuousAt sincExt2 0 := by
  have hpunct : ContinuousAt (fun s : ℝ => if s = 0 then (1 : ℝ) else Real.sin s / s) 0 := by
    rw [ContinuousAt]
    have hne : Tendsto (fun s : ℝ => if s = 0 then (1 : ℝ) else Real.sin s / s)
        (𝓝[≠] 0) (𝓝 1) := by
      have hEq : (fun s : ℝ => Real.sin s / s) =ᶠ[𝓝[≠] (0 : ℝ)]
          (fun s : ℝ => if s = 0 then (1 : ℝ) else Real.sin s / s) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s ≠ 0 := by simpa using hs
        simp [hs']
      exact Real.tendsto_sin_div_nhdsNE_zero.congr' hEq
    have hval : Tendsto (fun s : ℝ => if s = 0 then (1 : ℝ) else Real.sin s / s)
        (pure (0 : ℝ)) (𝓝 1) := by
      have h0 : (if (0 : ℝ) = 0 then (1 : ℝ) else Real.sin 0 / 0) = (1 : ℝ) := by simp
      simpa [h0] using
        tendsto_pure_nhds (fun s : ℝ => if s = 0 then (1 : ℝ) else Real.sin s / s) (0 : ℝ)
    have hall : Tendsto (fun s : ℝ => if s = 0 then (1 : ℝ) else Real.sin s / s)
        (𝓝[≠] 0 ⊔ pure (0 : ℝ)) (𝓝 1) := hne.sup hval
    rw [nhdsNE_sup_pure] at hall
    have h0 : (if (0 : ℝ) = 0 then (1 : ℝ) else Real.sin 0 / 0) = (1 : ℝ) := by simp
    simpa [h0] using hall
  exact hpunct

private lemma f2_eq_product (p : ℝ × ℝ) :
    f2 p = (2 * p.1 + 1) * sincExt2 (p.1 ^ 2 + p.2 ^ 2) := by
  by_cases hp : p = ((0 : ℝ), (0 : ℝ))
  · subst hp
    simp [f2, sincExt2]
  · have hqne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
      intro hq
      have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      exact hp (by ext <;> simp [h1, h2])
    have hqpos : 0 < p.1 ^ 2 + p.2 ^ 2 :=
      lt_of_le_of_ne (by positivity) hqne.symm
    unfold f2
    simp only [hp, ite_false, sincExt2, hqne]
    field_simp [hqpos.ne']

theorem p2 : p2_stmt := by
  unfold p2_stmt
  constructor
  · let q : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 + p.2 ^ 2
    let H : ℝ × ℝ → ℝ := fun p => (2 * p.1 + 1) * sincExt2 (q p)
    have hlin : ContinuousAt (fun p : ℝ × ℝ => 2 * p.1 + 1) ((0 : ℝ), (0 : ℝ)) := by
      fun_prop
    have hq : ContinuousAt q ((0 : ℝ), (0 : ℝ)) := by
      dsimp [q]; fun_prop
    have hq0 : q ((0 : ℝ), (0 : ℝ)) = 0 := by simp [q]
    have hcomp : ContinuousAt (fun p : ℝ × ℝ => sincExt2 (q p))
        ((0 : ℝ), (0 : ℝ)) := by
      have hg : ContinuousAt sincExt2 (q ((0 : ℝ), (0 : ℝ))) := by
        simpa [hq0] using continuousAt_sincExt2
      exact hg.comp hq
    have hH : ContinuousAt H ((0 : ℝ), (0 : ℝ)) := hlin.mul hcomp
    refine hH.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun p => f2_eq_product p
  · simp [f2]

end

end awesome_exams.ma127.final.y2023_fall.p2
