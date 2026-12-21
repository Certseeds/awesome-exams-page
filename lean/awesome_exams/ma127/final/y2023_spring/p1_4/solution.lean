module

public import awesome_exams.ma127.final.y2023_spring.p1_4.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p1_4

open Filter
open scoped Topology
open Real

public section

private lemma f14_axis (t : ℝ) : f14 (t, 0) = 1 := by
  unfold f14
  have h : t * 0 = 0 := by ring
  rw [h, Real.sin_zero, add_zero, Real.one_rpow]

private lemma diag_tendsto :
    Tendsto (fun n : ℕ => f14 ((1 : ℝ) / ((n : ℝ) + 1), (1 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (Real.exp (1 / 2))) := by
  let t : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
  let u : ℕ → ℝ := fun n => t n * t n
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htpos : ∀ n, 0 < t n := by
    intro n
    dsimp [t]
    positivity
  have htle : ∀ n, t n ≤ 1 := by
    intro n
    dsimp [t]
    refine (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr ?_
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => t n ^ 2) atTop (𝓝 0) := by
      simpa using ht.pow 2
    simpa [u, sq] using hsq
  have hune : ∀ᶠ n in atTop, u n ≠ 0 := by
    filter_upwards with n
    dsimp [u]
    positivity
  have hu : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu0 hune
  have hlogsin : HasDerivAt (fun s : ℝ => Real.log (1 + Real.sin s)) 1 0 := by
    have hsin : HasDerivAt (fun s : ℝ => 1 + Real.sin s) 1 0 := by
      have h := (Real.hasDerivAt_sin (0 : ℝ)).const_add 1
      simpa using h
    have hlog : HasDerivAt (fun x : ℝ => Real.log x) ((1 : ℝ)⁻¹)
        ((fun s : ℝ => 1 + Real.sin s) 0) := by
      have h := Real.hasDerivAt_log (x := (1 : ℝ)) one_ne_zero
      simpa using h
    have hcomp := HasDerivAt.comp (0 : ℝ) hlog hsin
    simpa [Function.comp_def] using hcomp
  have hratio : Tendsto (fun n : ℕ => Real.log (1 + Real.sin (u n)) / u n) atTop (𝓝 1) := by
    have hcomp := hlogsin.tendsto_slope_zero.comp hu
    refine hcomp.congr' ?_
    filter_upwards [hune] with n hn
    simp [div_eq_mul_inv, mul_comm]
  have hhalf : Tendsto (fun n : ℕ => Real.log (1 + Real.sin (u n)) * (1 / (2 * u n)))
      atTop (𝓝 (1 / 2)) := by
    have hmul := hratio.const_mul (1 / 2)
    convert hmul using 1
    · ext n
      have hn : u n ≠ 0 := by
        dsimp [u]
        positivity
      field_simp [hn]
    · norm_num
  have hexp : Tendsto (fun n : ℕ =>
      Real.exp (Real.log (1 + Real.sin (u n)) * (1 / (2 * u n))))
      atTop (𝓝 (Real.exp (1 / 2))) :=
    (Real.continuous_exp.tendsto (1 / 2)).comp hhalf
  refine hexp.congr' ?_
  filter_upwards with n
  have hupos : 0 < u n := by
    dsimp [u]
    positivity
  have hule1 : u n ≤ 1 := by
    dsimp [u]
    have h1 := htpos n
    have h2 := htle n
    nlinarith
  have hu_lt_pi : u n < Real.pi := by
    have : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    linarith
  have hsinpos : 0 < Real.sin (u n) := Real.sin_pos_of_pos_of_lt_pi hupos hu_lt_pi
  have hbasepos : 0 < 1 + Real.sin (u n) := by linarith
  unfold f14
  have hmul : t n * t n = u n := rfl
  have hden : t n ^ 2 + t n ^ 2 = 2 * u n := by
    dsimp [u]
    ring
  rw [hmul, hden, Real.rpow_def_of_pos hbasepos]

theorem p1_4 : p1_4_stmt := by
  unfold p1_4_stmt
  rintro ⟨L, hL⟩
  let t : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha0 : Tendsto (fun n : ℕ => (t n, (0 : ℝ))) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have h := ht.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using h
  have hane : ∀ᶠ n in atTop, (t n, (0 : ℝ)) ≠ ((0 : ℝ), (0 : ℝ)) := by
    filter_upwards with n
    intro h
    have ht0 : t n = 0 := congrArg Prod.fst h
    have htpos : 0 < t n := by
      dsimp [t]
      positivity
    linarith
  have ha : Tendsto (fun n : ℕ => (t n, (0 : ℝ))) atTop (𝓝[≠] ((0 : ℝ), (0 : ℝ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha0 hane
  have hcomp1 : Tendsto (fun n : ℕ => f14 (t n, 0)) atTop (𝓝 L) := hL.comp ha
  have hL1 : L = 1 := by
    have hconst : (fun n : ℕ => f14 (t n, 0)) = fun _ => (1 : ℝ) := by
      funext n
      exact f14_axis (t n)
    rw [hconst] at hcomp1
    exact tendsto_nhds_unique hcomp1 (tendsto_const_nhds (x := (1 : ℝ)))
  have hb0 : Tendsto (fun n : ℕ => (t n, t n)) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have h := ht.prodMk_nhds ht
    simpa using h
  have hbne : ∀ᶠ n in atTop, (t n, t n) ≠ ((0 : ℝ), (0 : ℝ)) := by
    filter_upwards with n
    intro h
    have ht0 : t n = 0 := congrArg Prod.fst h
    have htpos : 0 < t n := by
      dsimp [t]
      positivity
    linarith
  have hb : Tendsto (fun n : ℕ => (t n, t n)) atTop (𝓝[≠] ((0 : ℝ), (0 : ℝ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb0 hbne
  have hcomp2 : Tendsto (fun n : ℕ => f14 (t n, t n)) atTop (𝓝 L) := hL.comp hb
  have hLexp : L = Real.exp (1 / 2) := by
    have h2' : Tendsto (fun n : ℕ =>
        f14 ((1 : ℝ) / ((n : ℝ) + 1), (1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 L) := by
      simpa [t] using hcomp2
    exact tendsto_nhds_unique h2' diag_tendsto
  have hcontr : (1 : ℝ) = Real.exp (1 / 2) := hL1.symm.trans hLexp
  have hgt : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

end

end awesome_exams.ma127.final.y2023_spring.p1_4
