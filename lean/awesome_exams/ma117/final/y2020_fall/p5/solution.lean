module

public import awesome_exams.ma117.final.y2020_fall.p5.statement

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p5

open Filter
open scoped BigOperators Topology

public section

private noncomputable def H (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ))⁻¹

private lemma H_eq_harmonic (n : ℕ) : (harmonic n : ℝ) = H n := by
  unfold harmonic H
  simp [Rat.cast_sum, Rat.cast_inv]

private lemma H_sub_log_tendsto :
    Tendsto (fun n : ℕ => H n - Real.log (n : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have h := Real.tendsto_harmonic_sub_log
  refine h.congr' ?_
  filter_upwards with n
  rw [H_eq_harmonic n]

private lemma sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, f (k + 1)) = ∑ j ∈ Finset.Icc 1 n, f j
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, sum_range_succ_eq_sum_Icc f n]
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n) f]

private lemma sum_Icc_inv_shift (a n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ((a + k : ℕ) : ℝ)⁻¹) = H (a + n) - H a := by
  rw [← sum_range_succ_eq_sum_Icc (fun k : ℕ => ((a + k : ℕ) : ℝ)⁻¹) n]
  unfold H
  rw [Finset.sum_range_add (fun i : ℕ => (((i + 1 : ℕ) : ℝ))⁻¹) a n]
  rw [add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro i _hi
  have hidx : a + (i + 1) = a + i + 1 := by omega
  rw [hidx]

private lemma sum5_1_eq_H (n : ℕ) : sum5_1 n = 2 * H (2 * n) - H n - H (3 * n) := by
  by_cases hn : n = 0
  · subst hn
    simp [sum5_1, H]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    unfold sum5_1
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        (n : ℝ) / (2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) * (k : ℝ) + (k : ℝ) ^ 2) =
          ((n + k : ℕ) : ℝ)⁻¹ - ((2 * n + k : ℕ) : ℝ)⁻¹ := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hkpos : 0 < k := lt_of_lt_of_le (by norm_num) hk.1
      have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
      have hkRpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
      push_cast
      have h1 : (n : ℝ) + (k : ℝ) ≠ 0 := by linarith
      have h2 : 2 * (n : ℝ) + (k : ℝ) ≠ 0 := by linarith
      have h3 : 2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) * (k : ℝ) + (k : ℝ) ^ 2 ≠ 0 := by
        have hnn : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hnRpos
        have hkk : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hkRpos
        have hnk : 0 < (n : ℝ) * (k : ℝ) := mul_pos hnRpos hkRpos
        positivity
      field_simp [h1, h2, h3]
      ring
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_sub_distrib]
    have h1 := sum_Icc_inv_shift n n
    have h2 := sum_Icc_inv_shift (2 * n) n
    rw [h1, h2]
    rw [show n + n = 2 * n by omega, show 2 * n + n = 3 * n by omega]
    ring

private lemma sum5_1_tendsto_H :
    Tendsto (fun n : ℕ => 2 * H (2 * n) - H n - H (3 * n)) atTop
      (𝓝 (Real.log (4 / 3))) := by
  have hHlog := H_sub_log_tendsto
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun a ha => by omega⟩
  have h3n : Tendsto (fun n : ℕ => 3 * n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun a ha => by omega⟩
  have hA : Tendsto (fun n : ℕ => H (2 * n) - Real.log (((2 * n : ℕ) : ℝ))) atTop
      (𝓝 Real.eulerMascheroniConstant) := hHlog.comp h2n
  have hB : Tendsto (fun n : ℕ => H n - Real.log (n : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := hHlog
  have hC : Tendsto (fun n : ℕ => H (3 * n) - Real.log (((3 * n : ℕ) : ℝ))) atTop
      (𝓝 Real.eulerMascheroniConstant) := hHlog.comp h3n
  have hD : Tendsto (fun n : ℕ =>
      2 * Real.log (((2 * n : ℕ) : ℝ)) - Real.log (n : ℝ) -
        Real.log (((3 * n : ℕ) : ℝ))) atTop (𝓝 (Real.log (4 / 3))) := by
    have h43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hEq : (fun _ : ℕ => Real.log (4 / 3)) =ᶠ[atTop]
        (fun n : ℕ => 2 * Real.log (((2 * n : ℕ) : ℝ)) - Real.log (n : ℝ) -
          Real.log (((3 * n : ℕ) : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
      have h2nR : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
      have h3nR : ((3 * n : ℕ) : ℝ) = 3 * (n : ℝ) := by push_cast; ring
      rw [h2nR, h3nR]
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnpos.ne',
        Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hnpos.ne']
      rw [h43]
      ring
    exact Tendsto.congr' hEq tendsto_const_nhds
  have h2A : Tendsto (fun n : ℕ => 2 * (H (2 * n) - Real.log (((2 * n : ℕ) : ℝ))))
      atTop (𝓝 (2 * Real.eulerMascheroniConstant)) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hA
    simpa using h
  have hsum_lim : Tendsto (fun n : ℕ =>
      (2 * (H (2 * n) - Real.log (((2 * n : ℕ) : ℝ))) -
        (H n - Real.log (n : ℝ)) - (H (3 * n) - Real.log (((3 * n : ℕ) : ℝ)))) +
      (2 * Real.log (((2 * n : ℕ) : ℝ)) - Real.log (n : ℝ) -
        Real.log (((3 * n : ℕ) : ℝ))))
      atTop (𝓝 (Real.log (4 / 3))) := by
    have h1 := h2A.sub hB
    have h2 := h1.sub hC
    have h3 := h2.add hD
    have hlim : 2 * Real.eulerMascheroniConstant - Real.eulerMascheroniConstant -
        Real.eulerMascheroniConstant + Real.log (4 / 3) = Real.log (4 / 3) := by ring
    rwa [hlim] at h3
  have hEq : (fun n : ℕ =>
      2 * (H (2 * n) - Real.log (((2 * n : ℕ) : ℝ))) -
        (H n - Real.log (n : ℝ)) - (H (3 * n) - Real.log (((3 * n : ℕ) : ℝ))) +
      (2 * Real.log (((2 * n : ℕ) : ℝ)) - Real.log (n : ℝ) -
        Real.log (((3 * n : ℕ) : ℝ)))) =ᶠ[atTop]
      (fun n : ℕ => 2 * H (2 * n) - H n - H (3 * n)) :=
    Eventually.of_forall fun n => by ring
  exact Tendsto.congr' hEq hsum_lim

theorem p5_1 : p5_1_stmt := by
  unfold p5_1_stmt
  have hEq : (fun n : ℕ => 2 * H (2 * n) - H n - H (3 * n)) =ᶠ[atTop] sum5_1 :=
    Eventually.of_forall fun n => (sum5_1_eq_H n).symm
  exact Tendsto.congr' hEq sum5_1_tendsto_H


private lemma hasDerivAt_log_one_add (x : ℝ) (hx : -1 < x) :
    HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
  have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
    simpa using (hasDerivAt_id' x).const_add 1
  have h := hlin.log (by linarith : (1 + x) ≠ 0)
  simpa using h

private lemma hasDerivAt_A (x : ℝ) (hx : -1 < x) :
    HasDerivAt (fun y : ℝ => Real.log (1 + y) - y) (1 / (1 + x) - 1) x := by
  exact (hasDerivAt_log_one_add x hx).sub (hasDerivAt_id' x)

private lemma tendsto_log_one_add_div :
    Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) 1 0 := by
    have h := hasDerivAt_log_one_add 0 (by norm_num)
    convert h using 1
    norm_num
  have h := hlog.tendsto_slope
  have hfun : slope (fun y : ℝ => Real.log (1 + y)) 0 =
      fun x : ℝ => Real.log (1 + x) / x := by
    funext x
    rw [slope_def_field, show (1 + (0 : ℝ)) = 1 by norm_num, Real.log_one, sub_zero,
      sub_zero]
  rw [hfun] at h
  exact h

private lemma log_one_add_ne_zero {x : ℝ} (hx1 : -1 < x) (hx0 : x ≠ 0) :
    Real.log (1 + x) ≠ 0 := by
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hpos' : 0 < 1 + x := by linarith
    have h : Real.log (1 + x) < 0 := (Real.log_neg_iff hpos').mpr (by linarith)
    exact h.ne
  · have h : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
    exact h.ne'

private lemma base_pos_of_mem {x : ℝ} (hx1 : -1 < x) (hx0 : x ≠ 0) :
    0 < Real.log (1 + x) / x := by
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hpos1 : 0 < 1 + x := by linarith
    have hlog : Real.log (1 + x) < 0 := (Real.log_neg_iff hpos1).mpr (by linarith)
    exact div_pos_of_neg_of_neg hlog hneg
  · have hlog : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
    exact div_pos hlog hpos

private lemma tendsto_A_div_sq :
    Tendsto (fun x : ℝ => (Real.log (1 + x) - x) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
  have hnear : ∀ᶠ x in 𝓝[≠] (0 : ℝ), -1 < x :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num))
  have hderiv_sq : ∀ x : ℝ, deriv (fun y : ℝ => y ^ 2) x = 2 * x := by
    intro x
    simp
  have hdiv_lim : Tendsto
      (fun x : ℝ => deriv (fun y : ℝ => Real.log (1 + y) - y) x /
        deriv (fun y : ℝ => y ^ 2) x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
    have heq : (fun x : ℝ =>
        deriv (fun y : ℝ => Real.log (1 + y) - y) x /
          deriv (fun y : ℝ => y ^ 2) x) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun x : ℝ => -1 / (2 * (1 + x))) := by
      filter_upwards [hnear, self_mem_nhdsWithin] with x hx1 hxne
      have hx0 : x ≠ 0 := by simpa using hxne
      have h1 : deriv (fun y : ℝ => Real.log (1 + y) - y) x = 1 / (1 + x) - 1 :=
        (hasDerivAt_A x hx1).deriv
      rw [h1, hderiv_sq x]
      field_simp [hx0, show (1 + x) ≠ 0 by linarith]
      ring
    have hcont : ContinuousAt (fun x : ℝ => -1 / (2 * (1 + x))) 0 := by
      have hlin : ContinuousAt (fun x : ℝ => 2 * (1 + x)) 0 := by fun_prop
      exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (-1 : ℝ)) 0).div hlin
        (by norm_num)
    have hlim : Tendsto (fun x : ℝ => -1 / (2 * (1 + x)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
      have h := hcont.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)) (a := (0 : ℝ)))
      convert h using 1
      norm_num
    exact Tendsto.congr' heq.symm hlim
  refine deriv.lhopital_zero_nhdsNE
    (f := fun y : ℝ => Real.log (1 + y) - y) (g := fun y : ℝ => y ^ 2)
    (a := (0 : ℝ)) (l := 𝓝 (-(1 / 2 : ℝ))) ?_ ?_ ?_ ?_ hdiv_lim
  · filter_upwards [hnear] with x hx
    exact (hasDerivAt_A x hx).differentiableAt
  · filter_upwards [self_mem_nhdsWithin] with x hxne
    have hx0 : x ≠ 0 := by simpa using hxne
    rw [hderiv_sq x]
    exact mul_ne_zero two_ne_zero hx0
  · have hcontlog : ContinuousAt (fun y : ℝ => Real.log (1 + y)) 0 := by
      have hlin : ContinuousAt (fun y : ℝ => 1 + y) 0 := by fun_prop
      exact hlin.log (by norm_num)
    have hcont : ContinuousAt (fun y : ℝ => Real.log (1 + y) - y) 0 :=
      hcontlog.sub continuousAt_id
    have h : Tendsto (fun y : ℝ => Real.log (1 + y) - y) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h' := hcont.tendsto
      simpa [Real.log_one] using h'
    exact h.mono_left nhdsWithin_le_nhds
  · have hcont : ContinuousAt (fun y : ℝ => y ^ 2) (0 : ℝ) := by fun_prop
    have h : Tendsto (fun y : ℝ => y ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h' := hcont.tendsto
      simpa using h'
    exact h.mono_left nhdsWithin_le_nhds

private noncomputable def N5 (x : ℝ) : ℝ := x / (1 + x) - Real.log (1 + x)

private noncomputable def D5 (x : ℝ) : ℝ := x * Real.log (1 + x) * Real.exp x

private lemma tendsto_N_div_D :
    Tendsto (fun x : ℝ => N5 x / D5 x) (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
  have hnear : ∀ᶠ x in 𝓝[≠] (0 : ℝ), -1 < x :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num))
  have hAD := tendsto_A_div_sq
  have hInv : Tendsto (fun x : ℝ => 1 / (1 + x)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ => 1 / (1 + x)) 0 := by
      have hlin : ContinuousAt (fun x : ℝ => 1 + x) 0 := by fun_prop
      exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0).div hlin
        (by norm_num)
    have h := hcont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)) (a := (0 : ℝ)))
    convert h using 1
    norm_num
  have hlogdiv := tendsto_log_one_add_div
  have hexp1 : Tendsto (fun x : ℝ => Real.exp x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := Real.tendsto_exp_nhds_zero_nhds_one.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)) (a := (0 : ℝ)))
    simpa using h
  have hnum : Tendsto
      (fun x : ℝ => -(Real.log (1 + x) - x) / x ^ 2 - 1 / (1 + x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
    have h1 : Tendsto (fun x : ℝ => -(Real.log (1 + x) - x) / x ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
      have h := hAD.neg
      simpa only [neg_div, neg_neg] using h
    have h2 := h1.sub hInv
    have hlim : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rwa [hlim] at h2
  have hden : Tendsto
      (fun x : ℝ => (Real.log (1 + x) / x) * Real.exp x)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := hlogdiv.mul hexp1
    simpa using h
  have hquot : Tendsto
      (fun x : ℝ => (-(Real.log (1 + x) - x) / x ^ 2 - 1 / (1 + x)) /
        ((Real.log (1 + x) / x) * Real.exp x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
    have h := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    have hlim : (-(1 / 2 : ℝ)) / 1 = -(1 / 2 : ℝ) := by norm_num
    rwa [hlim] at h
  have heq : (fun x : ℝ =>
        (-(Real.log (1 + x) - x) / x ^ 2 - 1 / (1 + x)) /
          ((Real.log (1 + x) / x) * Real.exp x)) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun x : ℝ => N5 x / D5 x) := by
    filter_upwards [hnear, self_mem_nhdsWithin] with x hx1 hxne
    have hx0 : x ≠ 0 := by simpa using hxne
    have hlogne := log_one_add_ne_zero hx1 hx0
    dsimp [N5, D5]
    field_simp [hx0, show (1 + x) ≠ 0 by linarith, hlogne, Real.exp_ne_zero]
    ring
  exact Tendsto.congr' heq hquot

private lemma hasDerivAt_B (x : ℝ) (hx0 : x ≠ 0) (hx1 : -1 < x) :
    HasDerivAt (fun y : ℝ => Real.log (1 + y) / y)
      (((1 / (1 + x)) * x - Real.log (1 + x)) / x ^ 2) x := by
  have hlog := hasDerivAt_log_one_add x hx1
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
  have h := hlog.fun_div hid hx0
  convert h using 1
  ring

private lemma hasDerivAt_F5 (x : ℝ) (hx0 : x ≠ 0) (hx1 : -1 < x)
    (hB : 0 < Real.log (1 + x) / x) :
    HasDerivAt (fun y : ℝ => Real.log (Real.log (1 + y) / y))
      ((((1 / (1 + x)) * x - Real.log (1 + x)) / x ^ 2) /
        (Real.log (1 + x) / x)) x := by
  have hBderiv := hasDerivAt_B x hx0 hx1
  have h := hBderiv.log hB.ne'
  convert h using 1

private lemma hasDerivAt_G5 (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp x) x := by
  have h := (Real.hasDerivAt_exp x).sub_const 1
  simpa using h

private lemma tendsto_F_div_G :
    Tendsto (fun x : ℝ => (Real.log (Real.log (1 + x) / x)) / (Real.exp x - 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
  have hnear : ∀ᶠ x in 𝓝[≠] (0 : ℝ), -1 < x :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num))
  have hBpos : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < Real.log (1 + x) / x := by
    filter_upwards [hnear, self_mem_nhdsWithin] with x hx1 hxne
    have hx0 : x ≠ 0 := by simpa using hxne
    exact base_pos_of_mem hx1 hx0
  have hND := tendsto_N_div_D
  have hdiv : Tendsto
      (fun x : ℝ => deriv (fun y : ℝ => Real.log (Real.log (1 + y) / y)) x /
        deriv (fun y : ℝ => Real.exp y - 1) x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
    have heq : (fun x : ℝ =>
        deriv (fun y : ℝ => Real.log (Real.log (1 + y) / y)) x /
          deriv (fun y : ℝ => Real.exp y - 1) x) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun x : ℝ => N5 x / D5 x) := by
      filter_upwards [hnear, self_mem_nhdsWithin, hBpos] with x hx1 hxne hB
      have hx0 : x ≠ 0 := by simpa using hxne
      have hlogne := log_one_add_ne_zero hx1 hx0
      have hF := hasDerivAt_F5 x hx0 hx1 hB
      have hG := hasDerivAt_G5 x
      rw [hF.deriv, hG.deriv]
      dsimp [N5, D5]
      field_simp [hx0, show (1 + x) ≠ 0 by linarith, hlogne, Real.exp_ne_zero]
    exact Tendsto.congr' heq.symm hND
  have hFlim : Tendsto (fun x : ℝ => Real.log (Real.log (1 + x) / x))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hBlim := tendsto_log_one_add_div
    have hlogcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have h := hlogcont.tendsto.comp hBlim
    simpa [Function.comp_def, Real.log_one] using h
  have hGlim : Tendsto (fun x : ℝ => Real.exp x - 1) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hexp1 : Tendsto (fun x : ℝ => Real.exp x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      have h := Real.tendsto_exp_nhds_zero_nhds_one.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)) (a := (0 : ℝ)))
      simpa using h
    have h := hexp1.sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h
  refine deriv.lhopital_zero_nhdsNE
    (f := fun y : ℝ => Real.log (Real.log (1 + y) / y))
    (g := fun y : ℝ => Real.exp y - 1)
    (a := (0 : ℝ)) (l := 𝓝 (-(1 / 2 : ℝ))) ?_ ?_ ?_ ?_ hdiv
  · filter_upwards [hnear, self_mem_nhdsWithin, hBpos] with x hx1 hxne hB
    have hx0 : x ≠ 0 := by simpa using hxne
    exact (hasDerivAt_F5 x hx0 hx1 hB).differentiableAt
  · filter_upwards with x
    rw [(hasDerivAt_G5 x).deriv]
    exact Real.exp_ne_zero x
  · exact hFlim
  · exact hGlim

theorem p5_2 : p5_2_stmt := by
  unfold p5_2_stmt
  have hnear : ∀ᶠ x in 𝓝[≠] (0 : ℝ), -1 < x :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num))
  have hBpos : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < Real.log (1 + x) / x := by
    filter_upwards [hnear, self_mem_nhdsWithin] with x hx1 hxne
    have hx0 : x ≠ 0 := by simpa using hxne
    exact base_pos_of_mem hx1 hx0
  have hratio : Tendsto
      (fun x : ℝ => Real.log (Real.log (1 + x) / x) / (Real.exp x - 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := tendsto_F_div_G
  have hexp_lim : Tendsto
      (fun x : ℝ => Real.exp (Real.log (Real.log (1 + x) / x) / (Real.exp x - 1)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Real.exp (-(1 / 2 : ℝ)))) := by
    have h := (Real.continuous_exp.continuousAt (x := (-(1 / 2 : ℝ)))).tendsto.comp hratio
    simpa [Function.comp_def] using h
  have heq : (fun x : ℝ =>
      Real.exp (Real.log (Real.log (1 + x) / x) / (Real.exp x - 1)))
      =ᶠ[𝓝[≠] (0 : ℝ)] expr5_2 := by
    filter_upwards [hBpos, self_mem_nhdsWithin] with x hB hxne
    have hx0 : x ≠ 0 := by simpa using hxne
    have hexp_ne : Real.exp x - 1 ≠ 0 := by
      intro hzero
      apply hx0
      apply Real.exp_injective
      rw [Real.exp_zero]
      linarith
    unfold expr5_2
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hB]
    congr 1
    field_simp [hexp_ne]
  exact Tendsto.congr' heq hexp_lim

theorem p5 : p5_stmt := ⟨p5_1, p5_2⟩

end

end awesome_exams.ma117.final.y2020_fall.p5
