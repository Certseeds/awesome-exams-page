module

public import awesome_exams.ma127.midterm.y2024_spring.p6.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p6

open Filter Asymptotics
open scoped Topology

@[expose] public section

theorem p6_1 : p6_1_stmt := by
  unfold p6_1_stmt
  have hslope : Tendsto (fun u : ℝ => (Real.exp u - 1) / u) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h := (Real.hasDerivAt_exp 0).tendsto_slope
    have hfun : slope Real.exp (0 : ℝ) = fun u : ℝ => (Real.exp u - 1) / u := by
      funext u
      rw [slope_def_field]
      simp
    rw [hfun] at h
    simpa [Real.exp_zero] using h
  have hlittle := Real.exp_sub_sum_range_succ_isLittleO_pow (n := 2)
  have hsum : ∀ u : ℝ,
      (∑ i ∈ Finset.range (2 + 1), u ^ i / (i.factorial : ℝ)) = 1 + u + u ^ 2 / 2 := by
    intro u
    simp [Finset.sum_range_succ, Nat.factorial]
  have hO : (fun u : ℝ => Real.exp u - (1 + u + u ^ 2 / 2)) =o[𝓝 (0 : ℝ)]
      (fun u : ℝ => u ^ 2) := by
    simpa [hsum] using hlittle
  have hquot : Tendsto (fun u : ℝ => (Real.exp u - (1 + u + u ^ 2 / 2)) / u ^ 2)
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hzero : ∀ u : ℝ, u ^ 2 = 0 → Real.exp u - (1 + u + u ^ 2 / 2) = 0 := by
      intro u hu
      have hu0 : u = 0 := sq_eq_zero_iff.mp hu
      simp [hu0, Real.exp_zero]
    exact (isLittleO_iff_tendsto hzero).mp hO
  have hnum_aux : Tendsto
      (fun u : ℝ => -((Real.exp u - (1 + u + u ^ 2 / 2)) / u ^ 2) - 1 / 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((-1 : ℝ) / 2)) := by
    have hq_ne : Tendsto
        (fun u : ℝ => (Real.exp u - (1 + u + u ^ 2 / 2)) / u ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      hquot.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    have h := hq_ne.neg.sub_const (1 / 2)
    convert h using 1
    norm_num
  have hnum : Tendsto (fun u : ℝ => (u + 1 - Real.exp u) / u ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((-1 : ℝ) / 2)) := by
    refine hnum_aux.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := by simpa using hu
    field_simp [hu0]
    ring
  have hq : Tendsto
      (fun u : ℝ => ((u + 1 - Real.exp u) / u ^ 2) / ((Real.exp u - 1) / u))
      (𝓝[≠] (0 : ℝ)) (𝓝 (((-1 : ℝ) / 2) / 1)) :=
    hnum.div hslope (by norm_num)
  have hg : Tendsto (fun u : ℝ => 1 / (Real.exp u - 1) - 1 / u)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((-1 : ℝ) / 2)) := by
    have hq' : Tendsto
        (fun u : ℝ => ((u + 1 - Real.exp u) / u ^ 2) / ((Real.exp u - 1) / u))
        (𝓝[≠] (0 : ℝ)) (𝓝 ((-1 : ℝ) / 2)) := by simpa using hq
    refine hq'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := by simpa using hu
    have hexp : Real.exp u - 1 ≠ 0 := by
      intro h0
      have h1 : Real.exp u = 1 := by linarith
      exact hu0 (Real.exp_injective (by simpa [Real.exp_zero] using h1))
    field_simp [hu0, hexp]
    ring
  have hg_gt : Tendsto (fun u : ℝ => 1 / (Real.exp u - 1) - 1 / u)
      (𝓝[>] (0 : ℝ)) (𝓝 ((-1 : ℝ) / 2)) :=
    tendsto_nhdsWithin_mono_left (s := Set.Ioi (0 : ℝ)) (t := {0}ᶜ)
      (by intro u hu; exact ne_of_gt hu) hg
  have hcomp : Tendsto
      ((fun u : ℝ => 1 / (Real.exp u - 1) - 1 / u) ∘ fun x : ℝ => x⁻¹)
      atTop (𝓝 ((-1 : ℝ) / 2)) :=
    hg_gt.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  have hfun : (fun x : ℝ => 1 / (Real.exp (1 / x) - 1) - x) =
      ((fun u : ℝ => 1 / (Real.exp u - 1) - 1 / u) ∘ fun x : ℝ => x⁻¹) := by
    funext x
    simp [one_div, inv_inv]
  rw [hfun]
  exact hcomp

private lemma taylor_exp_two_apply (x : ℝ) :
    taylorWithinEval Real.exp 2 Set.univ 0 x = 1 + x + x ^ 2 / 2 := by
  rw [taylor_within_apply]
  simp [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  ring

private lemma taylor_cos_three_apply (x : ℝ) :
    taylorWithinEval Real.cos 3 Set.univ 0 x = 1 - x ^ 2 / 2 := by
  rw [taylor_within_apply]
  simp [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_eq_iterate]
  ring

private lemma iteratedDeriv_log_two : iteratedDeriv 2 Real.log 1 = -1 := by
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  rw [show deriv Real.log = fun x : ℝ => x⁻¹ by exact Real.deriv_log']
  rw [deriv_inv']
  norm_num

private lemma iteratedDerivWithin_log_one :
    iteratedDerivWithin 1 Real.log (Set.Ioi (0 : ℝ)) 1 = 1 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (isOpen_Ioi.uniqueDiffOn)
    ((Real.contDiffAt_log).mpr one_ne_zero) (Set.mem_Ioi.mpr one_pos)]
  rw [iteratedDeriv_one, Real.deriv_log]
  norm_num

private lemma iteratedDerivWithin_log_two :
    iteratedDerivWithin 2 Real.log (Set.Ioi (0 : ℝ)) 1 = -1 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (isOpen_Ioi.uniqueDiffOn)
    ((Real.contDiffAt_log).mpr one_ne_zero) (Set.mem_Ioi.mpr one_pos)]
  exact iteratedDeriv_log_two

private lemma taylor_log_two_apply (y : ℝ) :
    taylorWithinEval Real.log 2 (Set.Ioi (0 : ℝ)) 1 y =
      (y - 1) - (y - 1) ^ 2 / 2 := by
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [zero_add, Real.log_one, iteratedDerivWithin_log_one,
    Nat.factorial_zero, Nat.factorial_one]
  norm_num
  rw [iteratedDerivWithin_log_two]
  ring

private lemma tendsto_exp_rem_zero_full :
    Tendsto (fun x : ℝ => (Real.exp x - (1 + x + x ^ 2 / 2)) / x ^ 2)
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have h := Real.taylor_tendsto (f := Real.exp) (x₀ := 0) (n := 2) (s := Set.univ)
    convex_univ (Set.mem_univ 0) Real.contDiff_exp.contDiffOn
  rw [nhdsWithin_univ] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  rw [taylor_exp_two_apply]
  ring

private lemma tendsto_exp_rem_zero :
    Tendsto (fun x : ℝ => (Real.exp x - (1 + x + x ^ 2 / 2)) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
  tendsto_exp_rem_zero_full.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))

private lemma tendsto_cos_rem_zero :
    Tendsto (fun x : ℝ => (Real.cos x - (1 - x ^ 2 / 2)) / x ^ 3)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have h := Real.taylor_tendsto (f := Real.cos) (x₀ := 0) (n := 3) (s := Set.univ)
    convex_univ (Set.mem_univ 0) Real.contDiff_cos.contDiffOn
  rw [nhdsWithin_univ] at h
  have h' : Tendsto (fun x : ℝ => (Real.cos x - (1 - x ^ 2 / 2)) / x ^ 3)
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    refine h.congr' (Eventually.of_forall fun x => ?_)
    rw [taylor_cos_three_apply]
    ring
  exact h'.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))

private lemma tendsto_log_taylor :
    Tendsto (fun y : ℝ => (Real.log y - ((y - 1) - (y - 1) ^ 2 / 2)) / (y - 1) ^ 2)
      (𝓝[Set.Ioi (0 : ℝ)] 1) (𝓝 (0 : ℝ)) := by
  have hcont : ContDiffOn ℝ (2 : ℕ) Real.log (Set.Ioi (0 : ℝ)) :=
    Real.contDiffOn_log.mono (by intro y hy; exact ne_of_gt hy)
  have h := Real.taylor_tendsto (f := Real.log) (x₀ := 1) (n := 2)
    (s := Set.Ioi (0 : ℝ)) (convex_Ioi 0) (Set.mem_Ioi.mpr one_pos) hcont
  refine h.congr' (Eventually.of_forall fun y => ?_)
  rw [taylor_log_two_apply]

private lemma tendsto_cos_to_one_within :
    Tendsto (fun x : ℝ => Real.cos x) (𝓝[≠] (0 : ℝ)) (𝓝[Set.Ioi (0 : ℝ)] 1) := by
  have hbase : Tendsto (fun x : ℝ => Real.cos x) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hcont := (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto
    have h0 : Tendsto (fun x : ℝ => Real.cos x) (𝓝 (0 : ℝ)) (𝓝 (Real.cos 0)) := hcont
    rw [Real.cos_zero] at h0
    exact h0.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), Real.cos x ∈ Set.Ioi (0 : ℝ) := by
    have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x ∈ Set.Ioi (0 : ℝ) := by
      have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (Real.cos 0) :=
        isOpen_Ioi.mem_nhds (by simp [Real.cos_zero])
      exact (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.eventually hmem
    exact hpos.filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun x => Real.cos x) hbase hev

private lemma tendsto_log_cos_rem_zero :
    Tendsto (fun x : ℝ =>
        (Real.log (Real.cos x) -
          ((Real.cos x - 1) - (Real.cos x - 1) ^ 2 / 2)) / (Real.cos x - 1) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have h := tendsto_log_taylor.comp tendsto_cos_to_one_within
  simpa [Function.comp_def] using h

private lemma tendsto_x_nhdsNE_zero :
    Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hcont : ContinuousAt (fun x : ℝ => x) 0 := continuous_id.continuousAt
  simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))

private lemma tendsto_x_sq_nhdsNE_zero :
    Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hcont : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))

private lemma tendsto_exp_lin_rem_div :
    Tendsto (fun x : ℝ => (Real.exp x - 1 - x) / x) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hx := tendsto_x_nhdsNE_zero
  have hprod : Tendsto
      (fun x : ℝ => (Real.exp x - (1 + x + x ^ 2 / 2)) / x ^ 2 * x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 * 0)) := tendsto_exp_rem_zero.mul hx
  have hxhalf : Tendsto (fun x : ℝ => x / 2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 / 2)) := hx.div_const 2
  have hsum : Tendsto
      (fun x : ℝ => (Real.exp x - (1 + x + x ^ 2 / 2)) / x ^ 2 * x + x / 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 * 0 + 0 / 2)) := hprod.add hxhalf
  have hsum' : Tendsto
      (fun x : ℝ => (Real.exp x - (1 + x + x ^ 2 / 2)) / x ^ 2 * x + x / 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by simpa using hsum
  refine hsum'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hxne
  have hx0 : x ≠ 0 := by simpa using hxne
  field_simp [hx0]
  ring

private lemma tendsto_exp_sq_rem_div :
    Tendsto (fun x : ℝ => (Real.exp (x ^ 2) - 1 - x ^ 2) / x ^ 3)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hx := tendsto_x_nhdsNE_zero
  have hx2 := tendsto_x_sq_nhdsNE_zero
  have hcomp := tendsto_exp_rem_zero_full.comp hx2
  have hcomp' : Tendsto
      (fun x : ℝ => (Real.exp (x ^ 2) - (1 + x ^ 2 + (x ^ 2) ^ 2 / 2)) / (x ^ 2) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def] using hcomp
  have hprod : Tendsto
      (fun x : ℝ =>
        (Real.exp (x ^ 2) - (1 + x ^ 2 + (x ^ 2) ^ 2 / 2)) / (x ^ 2) ^ 2 * x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 * 0)) := hcomp'.mul hx
  have hxhalf : Tendsto (fun x : ℝ => x / 2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 / 2)) := hx.div_const 2
  have hsum : Tendsto
      (fun x : ℝ =>
        (Real.exp (x ^ 2) - (1 + x ^ 2 + (x ^ 2) ^ 2 / 2)) / (x ^ 2) ^ 2 * x + x / 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 * 0 + 0 / 2)) := hprod.add hxhalf
  have hsum' : Tendsto
      (fun x : ℝ =>
        (Real.exp (x ^ 2) - (1 + x ^ 2 + (x ^ 2) ^ 2 / 2)) / (x ^ 2) ^ 2 * x + x / 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by simpa using hsum
  refine hsum'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hxne
  have hx0 : x ≠ 0 := by simpa using hxne
  field_simp [hx0]
  ring

private lemma tendsto_cos_minus_one_div_sq :
    Tendsto (fun x : ℝ => (Real.cos x - 1) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((-1 : ℝ) / 2)) := by
  have hx := tendsto_x_nhdsNE_zero
  have h := (hx.mul tendsto_cos_rem_zero).add_const (-1 / 2)
  have h' : Tendsto
      (fun x : ℝ => x * ((Real.cos x - (1 - x ^ 2 / 2)) / x ^ 3) + (-1 / 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-1 / 2)) := by
    simpa using h
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hxne
  have hx0 : x ≠ 0 := by simpa using hxne
  field_simp [hx0]
  ring

private lemma tendsto_cos_minus_one_sq_div_cube :
    Tendsto (fun x : ℝ => (Real.cos x - 1) ^ 2 / x ^ 3)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hx := tendsto_x_nhdsNE_zero
  have hr := tendsto_cos_minus_one_div_sq
  have h := (hr.mul hr).mul hx
  have h' : Tendsto
      (fun x : ℝ => ((Real.cos x - 1) / x ^ 2) * ((Real.cos x - 1) / x ^ 2) * x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using h
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hxne
  have hx0 : x ≠ 0 := by simpa using hxne
  field_simp [hx0]

private lemma tendsto_logCosRem3 :
    Tendsto
      (fun x : ℝ => (Real.log (Real.cos x) -
        ((Real.cos x - 1) - (Real.cos x - 1) ^ 2 / 2)) / x ^ 3)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hu2 := tendsto_cos_minus_one_sq_div_cube
  have hR := tendsto_log_cos_rem_zero
  have h := hu2.mul hR
  have h' : Tendsto
      (fun x : ℝ => ((Real.cos x - 1) ^ 2 / x ^ 3) *
        ((Real.log (Real.cos x) -
          ((Real.cos x - 1) - (Real.cos x - 1) ^ 2 / 2)) / (Real.cos x - 1) ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using h
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hxne
  have hx0 : x ≠ 0 := by simpa using hxne
  by_cases hu : Real.cos x - 1 = 0
  · have hcos1 : Real.cos x = 1 := by linarith
    simp [hcos1]
  · field_simp [hx0, hu]

private lemma tendsto_c_surface :
    Tendsto (fun x : ℝ => (2 * Real.log (Real.cos x) + x ^ 2) / x ^ 3)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hS : Tendsto (fun x : ℝ => (Real.cos x - (1 - x ^ 2 / 2)) / x ^ 3)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := tendsto_cos_rem_zero
  have hu2 := tendsto_cos_minus_one_sq_div_cube
  have hR3 := tendsto_logCosRem3
  have h := ((hS.const_mul 2).sub hu2).add (hR3.const_mul 2)
  have h' : Tendsto
      (fun x : ℝ => 2 * ((Real.cos x - (1 - x ^ 2 / 2)) / x ^ 3) -
        (Real.cos x - 1) ^ 2 / x ^ 3 +
        2 * ((Real.log (Real.cos x) -
          ((Real.cos x - 1) - (Real.cos x - 1) ^ 2 / 2)) / x ^ 3))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using h
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hxne
  have hx0 : x ≠ 0 := by simpa using hxne
  field_simp [hx0]
  ring

theorem p6_2 : p6_2_stmt := by
  unfold p6_2_stmt
  have hexp1 : Tendsto (fun x : ℝ => Real.exp x) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto
    have h0 : Tendsto Real.exp (𝓝 (0 : ℝ)) (𝓝 (Real.exp 0)) := h
    rw [Real.exp_zero] at h0
    exact h0.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hA := tendsto_exp_lin_rem_div
  have hB := tendsto_exp_sq_rem_div
  have hC := tendsto_c_surface
  have hBprod : Tendsto
      (fun x : ℝ => Real.exp x * ((Real.exp (x ^ 2) - 1 - x ^ 2) / x ^ 3))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := hexp1.mul hB
    simpa using h
  have htotal : Tendsto
      (fun x : ℝ => 1 + (Real.exp x - 1 - x) / x +
        Real.exp x * ((Real.exp (x ^ 2) - 1 - x ^ 2) / x ^ 3) +
        (2 * Real.log (Real.cos x) + x ^ 2) / x ^ 3)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds
    have h := ((h1.add hA).add hBprod).add hC
    simpa using h
  refine htotal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hxne
  have hx0 : x ≠ 0 := by simpa using hxne
  rw [show x ^ 2 + x = x + x ^ 2 by ring, Real.exp_add]
  field_simp [hx0]
  ring

end

end awesome_exams.ma127.midterm.y2024_spring.p6
