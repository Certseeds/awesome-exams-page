module

public import awesome_exams.ma127.final.y2022_spring.p4.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p4

open Filter
open scoped Topology

public section

private lemma taylor_sin_three :
    taylorWithinEval Real.sin 3 Set.univ 0 = fun t : ℝ => t - t ^ 3 / 6 := by
  funext t
  rw [taylor_within_apply]
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

private lemma tendsto_sin_sub_self_div_cube :
    Tendsto (fun t : ℝ => (Real.sin t - t) / t ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 6 : ℝ))) := by
  have h := Real.taylor_tendsto (f := Real.sin) (x₀ := 0) (n := 3) (s := Set.univ)
    convex_univ (Set.mem_univ 0) Real.contDiff_sin.contDiffOn
  rw [nhdsWithin_univ] at h
  have hq : Tendsto (fun t : ℝ => (Real.sin t - (t - t ^ 3 / 6)) / t ^ 3)
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    refine h.congr' (Eventually.of_forall fun t => ?_)
    rw [show taylorWithinEval Real.sin 3 Set.univ 0 t = t - t ^ 3 / 6 from
      congrFun taylor_sin_three t]
    simp only [sub_zero]
  have hq' : Tendsto (fun t : ℝ => (Real.sin t - (t - t ^ 3 / 6)) / t ^ 3)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    hq.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto
      (fun t : ℝ => (Real.sin t - (t - t ^ 3 / 6)) / t ^ 3 - (1 / 6 : ℝ))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 - (1 / 6 : ℝ))) :=
    hq'.sub tendsto_const_nhds
  have hcongr : (fun t : ℝ => (Real.sin t - t) / t ^ 3) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun t : ℝ => (Real.sin t - (t - t ^ 3 / 6)) / t ^ 3 - (1 / 6 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := by simpa using ht
    field_simp [ht0]
    ring
  have h' := hsub.congr' hcongr.symm
  convert h' using 1
  ring_nf

theorem p4 : p4_stmt := by
  unfold p4_stmt
  have hlim := tendsto_sin_sub_self_div_cube
  have ht0 : Tendsto (fun n : ℕ => 2 / (n + 1 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => (2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((2 : ℝ) * 0)) :=
      h1.const_mul 2
    convert h2 using 1
    · funext n
      rw [div_eq_mul_one_div, one_div]
    · norm_num
  have ht : Tendsto (fun n : ℕ => 2 / (n + 1 : ℝ)) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0 ?_
    filter_upwards with n
    exact div_ne_zero (by norm_num) (by positivity)
  have hcomp : Tendsto
      (fun n : ℕ => (Real.sin (2 / (n + 1 : ℝ)) - 2 / (n + 1 : ℝ)) /
        (2 / (n + 1 : ℝ)) ^ 3) atTop (𝓝 (-(1 / 6 : ℝ))) :=
    hlim.comp ht
  have hscaled := hcomp.const_mul 8
  have hseq : ∀ n : ℕ, seq4 n =
      8 * ((Real.sin (2 / (n + 1 : ℝ)) - 2 / (n + 1 : ℝ)) /
        (2 / (n + 1 : ℝ)) ^ 3) := by
    intro n
    unfold seq4
    have hm : (n + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    field_simp [hm, h2]
    ring
  have hseqfun : (fun n : ℕ => seq4 n) = fun n : ℕ =>
      8 * ((Real.sin (2 / (n + 1 : ℝ)) - 2 / (n + 1 : ℝ)) /
        (2 / (n + 1 : ℝ)) ^ 3) := by
    funext n
    exact hseq n
  change Tendsto (fun n : ℕ => seq4 n) atTop (𝓝 (-4 / 3 : ℝ))
  rw [hseqfun]
  convert hscaled using 1
  norm_num

end

end awesome_exams.ma127.final.y2022_spring.p4
