module

public import awesome_exams.ma127.midterm.y2021_spring.p9.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.OuterMeasure.Defs -- shake: keep
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2021_spring.p9

@[expose] public section

open Filter MeasureTheory Asymptotics
open scoped Topology

private lemma tendsto_A :
    Tendsto (fun x : ℝ => ((1 - x) * Real.exp x - 1) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 : ℝ) / 2)) := by
  have he0 := Real.exp_sub_sum_range_succ_isLittleO_pow 2
  let E : ℝ → ℝ := fun x => Real.exp x - (1 + x + x ^ 2 / 2)
  have hE : E =o[𝓝 (0 : ℝ)] fun x : ℝ => x ^ 2 := by
    have hsum : ∀ x : ℝ, (∑ i ∈ Finset.range 3, x ^ i / ((i.factorial : ℕ) : ℝ)) =
        1 + x + x ^ 2 / 2 := by
      intro x
      simp [Finset.sum_range_succ, Nat.factorial]
    have hfun : (fun x : ℝ => Real.exp x -
        ∑ i ∈ Finset.range 3, x ^ i / ((i.factorial : ℕ) : ℝ)) = E := by
      funext x
      simp [E, hsum x]
    rwa [hfun] at he0
  have hEdiv : Tendsto (fun x : ℝ => E x / x ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) :=
    hE.tendsto_div_nhds_zero
  have hEdiv' : Tendsto (fun x : ℝ => (1 - x) * (E x / x ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 - x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      have hcont : Continuous (fun x : ℝ => (1 : ℝ) - x) := by fun_prop
      have h := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa using h
    have h2 := hEdiv.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    have hm := h1.mul h2
    simpa using hm
  have hG : Tendsto (fun x : ℝ => (((1 - x) * (1 + x + x ^ 2 / 2) - 1) / x ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 : ℝ) / 2)) := by
    have hcont : Continuous (fun x : ℝ => -(1 : ℝ) / 2 - x / 2) := by fun_prop
    have hlim : Tendsto (fun x : ℝ => -(1 : ℝ) / 2 - x / 2) (𝓝[≠] (0 : ℝ))
        (𝓝 (-(1 : ℝ) / 2)) := by
      have h := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa using h
    have heq : (fun x : ℝ => (((1 - x) * (1 + x + x ^ 2 / 2) - 1) / x ^ 2)) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun x : ℝ => -(1 : ℝ) / 2 - x / 2 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := by simpa using hx
      field_simp [hx0]
      ring
    exact hlim.congr' heq.symm
  have hsum : Tendsto (fun x : ℝ =>
      (((1 - x) * (1 + x + x ^ 2 / 2) - 1) / x ^ 2) + (1 - x) * (E x / x ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 : ℝ) / 2 + 0)) := hG.add hEdiv'
  have hmain : (fun x : ℝ => ((1 - x) * Real.exp x - 1) / x ^ 2) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun x : ℝ => (((1 - x) * (1 + x + x ^ 2 / 2) - 1) / x ^ 2) +
        (1 - x) * (E x / x ^ 2) := by
    filter_upwards with x
    simp only [E]
    ring
  have hres := hsum.congr' hmain.symm
  simpa using hres

private lemma B_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) ^ 4 + 1) - (n : ℝ) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_pow (1 : ℝ) 2 (by norm_num))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hBnonneg : 0 ≤ Real.sqrt ((n : ℝ) ^ 4 + 1) - (n : ℝ) ^ 2 := by
    have hle : (n : ℝ) ^ 2 ≤ Real.sqrt ((n : ℝ) ^ 4 + 1) := by
      rw [Real.le_sqrt (sq_nonneg _) (by positivity)]
      have hsq : ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 := by ring
      rw [hsq]
      linarith
    linarith
  have hBle : Real.sqrt ((n : ℝ) ^ 4 + 1) - (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
    have hz_nonneg : 0 ≤ (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 := by
      exact add_nonneg (sq_nonneg _) (one_div_nonneg.mpr (sq_nonneg _))
    have hz_sq : ((n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2) ^ 2 =
        (n : ℝ) ^ 4 + 2 + 1 / (n : ℝ) ^ 4 := by
      field_simp [hnpos.ne']
      ring
    have hsqrt_le : Real.sqrt ((n : ℝ) ^ 4 + 1) ≤ (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 := by
      rw [Real.sqrt_le_iff]
      constructor
      · exact hz_nonneg
      · rw [hz_sq]
        have hpos : 0 ≤ 1 / (n : ℝ) ^ 4 := by positivity
        linarith
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hBnonneg]
  exact hBle

theorem p9 : p9_stmt := by
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact Filter.Tendsto.const_div_atTop tendsto_natCast_atTop_atTop (1 : ℝ)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hne : (1 : ℝ) / (n : ℝ) ≠ 0 := div_ne_zero one_ne_zero hnpos.ne'
      simpa using hne
  have hA : Tendsto (fun n : ℕ => ((1 - (1 : ℝ) / (n : ℝ)) * Real.exp (1 / (n : ℝ)) - 1) /
      ((1 : ℝ) / (n : ℝ)) ^ 2) atTop (𝓝 (-(1 : ℝ) / 2)) :=
    tendsto_A.comp ht
  have heqA : (fun n : ℕ => ((1 - (1 : ℝ) / (n : ℝ)) * Real.exp (1 / (n : ℝ)) - 1) /
      ((1 : ℝ) / (n : ℝ)) ^ 2) =ᶠ[atTop]
      fun n : ℕ => ((n : ℝ) ^ 2 - (n : ℝ)) * Real.exp (1 / (n : ℝ)) - (n : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    field_simp [hnpos.ne']
  have hA' : Tendsto (fun n : ℕ =>
      ((n : ℝ) ^ 2 - (n : ℝ)) * Real.exp (1 / (n : ℝ)) - (n : ℝ) ^ 2)
      atTop (𝓝 (-(1 : ℝ) / 2)) := hA.congr' heqA
  have hB := B_tendsto
  have hsub := hA'.sub hB
  have hfun : (fun n : ℕ =>
      (((n : ℝ) ^ 2 - (n : ℝ)) * Real.exp (1 / (n : ℝ)) - (n : ℝ) ^ 2) -
        (Real.sqrt ((n : ℝ) ^ 4 + 1) - (n : ℝ) ^ 2)) =
      fun n : ℕ => ((n : ℝ) ^ 2 - (n : ℝ)) * Real.exp (1 / (n : ℝ)) -
        Real.sqrt ((n : ℝ) ^ 4 + 1) := by
    funext n
    ring
  rw [hfun] at hsub
  simpa [p9_stmt, one_div] using hsub

end

end awesome_exams.ma127.midterm.y2021_spring.p9
