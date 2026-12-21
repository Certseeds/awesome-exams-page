module

public import awesome_exams.ma127.final.y2024_spring.p1_5.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p1_5

open Filter
open scoped Topology BigOperators

public section

private lemma converges_iff_tendsto {a : ℕ → ℝ} :
    Converges15 a ↔
      ∃ A : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) atTop (𝓝 A) := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hA
    exact hA
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    exact hA

private lemma tendsto_terms_zero {a : ℕ → ℝ} (h : Converges15 a) :
    Tendsto a atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := converges_iff_tendsto.mp h
  have h1 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), a i) atTop (𝓝 A) :=
    hA.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (n + 1), a i) -
      (∑ i ∈ Finset.range n, a i)) atTop (𝓝 (A - A)) := h1.sub hA
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards with n
  rw [Finset.sum_range_succ]
  ring

private lemma not_converges_of_atTop_le {a B : ℕ → ℝ}
    (hB : Tendsto B atTop atTop)
    (h : ∀ᶠ n in atTop, B n ≤ ∑ i ∈ Finset.range n, a i) :
    ¬ Converges15 a := by
  intro hconv
  obtain ⟨A, hA⟩ := converges_iff_tendsto.mp hconv
  have hlt : ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, a i) < A + 1 := by
    have hev := (Metric.tendsto_nhds.mp hA) 1 (by norm_num)
    filter_upwards [hev] with n hn
    rw [Real.dist_eq] at hn
    have := (abs_lt.mp hn).2
    linarith
  have hBev : ∀ᶠ n in atTop, A + 1 < B n := hB.eventually_gt_atTop (A + 1)
  obtain ⟨n, hle, hsn, hbn⟩ := (h.and (hlt.and hBev)).exists
  linarith

private lemma exp_sub_one_le_exp_div (k : ℝ) (hk : 0 < k) (hk1 : 1 ≤ k) :
    Real.exp (1 / k) - 1 ≤ Real.exp 1 / k := by
  have hsec := convexOn_exp.secant_mono (by simp : (0 : ℝ) ∈ Set.univ)
    (by simp : (1 / k) ∈ Set.univ) (by simp : (1 : ℝ) ∈ Set.univ)
    (by positivity) (by norm_num) (by
      rw [one_div]
      exact inv_le_one_of_one_le₀ hk1)
  simp only [Real.exp_zero, sub_zero, one_div] at hsec
  have hkne : k ≠ 0 := hk.ne'
  have hineq : Real.exp (1 / k) - 1 ≤ (Real.exp 1 - 1) * (1 / k) := by
    have hpos : 0 ≤ 1 / k := by positivity
    have := mul_le_mul_of_nonneg_right hsec hpos
    field_simp [hkne] at this ⊢
    linarith
  have hexp1 : Real.exp 1 - 1 ≤ Real.exp 1 := by linarith [Real.exp_pos 1]
  calc Real.exp (1 / k) - 1 ≤ (Real.exp 1 - 1) * (1 / k) := hineq
    _ ≤ Real.exp 1 * (1 / k) := by gcongr
    _ = Real.exp 1 / k := by ring

private noncomputable def aA (n : ℕ) : ℝ :=
  2 / ((((n : ℝ) + 1) ^ 2) * (Real.exp (1 / ((n : ℝ) + 1)) - 1))

private lemma aA_pos (n : ℕ) : 0 < aA n := by
  unfold aA
  have hkpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1kpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hexpgt : 1 < Real.exp (1 / ((n : ℝ) + 1)) := Real.one_lt_exp_iff.mpr h1kpos
  have hdenpos : 0 < (((n : ℝ) + 1) ^ 2) * (Real.exp (1 / ((n : ℝ) + 1)) - 1) :=
    mul_pos (sq_pos_of_pos hkpos) (by linarith)
  exact div_pos (by norm_num) hdenpos

private lemma aA_limit :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 *
      (Real.exp (1 / ((n : ℝ) + 1)) - 1) * aA n) atTop (𝓝 (2 : ℝ)) := by
  have hfun : (fun n : ℕ => ((n : ℝ) + 1) ^ 2 *
      (Real.exp (1 / ((n : ℝ) + 1)) - 1) * aA n) = fun _ : ℕ => (2 : ℝ) := by
    funext n
    unfold aA
    have hkpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1kpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hexpgt : 1 < Real.exp (1 / ((n : ℝ) + 1)) := Real.one_lt_exp_iff.mpr h1kpos
    have hdenne : (((n : ℝ) + 1) ^ 2) * (Real.exp (1 / ((n : ℝ) + 1)) - 1) ≠ 0 := by
      exact (mul_pos (sq_pos_of_pos hkpos) (by linarith)).ne'
    field_simp [hdenne]
  rw [hfun]
  exact tendsto_const_nhds

private lemma aA_diverges : ¬ Converges15 aA := by
  have hH : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1))
      atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hcpos : (0 : ℝ) < 2 / Real.exp 1 := by positivity
  have hB : Tendsto (fun n : ℕ =>
      (2 / Real.exp 1) * (∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)))
      atTop atTop := hH.const_mul_atTop hcpos
  apply not_converges_of_atTop_le hB
  filter_upwards with n
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold aA
  have hkpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hk1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (i : ℝ) := by positivity
    linarith
  have hexpgt : 1 < Real.exp (1 / ((i : ℝ) + 1)) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  have hexppos : 0 < Real.exp (1 / ((i : ℝ) + 1)) - 1 := by linarith
  have hle1 := exp_sub_one_le_exp_div ((i : ℝ) + 1) hkpos hk1
  have hdenle : (((i : ℝ) + 1) ^ 2) * (Real.exp (1 / ((i : ℝ) + 1)) - 1) ≤
      Real.exp 1 * ((i : ℝ) + 1) := by
    calc (((i : ℝ) + 1) ^ 2) * (Real.exp (1 / ((i : ℝ) + 1)) - 1)
        ≤ (((i : ℝ) + 1) ^ 2) * (Real.exp 1 / ((i : ℝ) + 1)) := by gcongr
      _ = Real.exp 1 * ((i : ℝ) + 1) := by field_simp [hkpos.ne']
  have hdenpos : 0 < (((i : ℝ) + 1) ^ 2) * (Real.exp (1 / ((i : ℝ) + 1)) - 1) :=
    mul_pos (sq_pos_of_pos hkpos) hexppos
  have hrhs : 0 < Real.exp 1 * ((i : ℝ) + 1) := by positivity
  calc (2 / Real.exp 1) * (1 / ((i : ℝ) + 1))
      = 2 / (Real.exp 1 * ((i : ℝ) + 1)) := by field_simp [hkpos.ne', (Real.exp_pos 1).ne']
    _ ≤ 2 / ((((i : ℝ) + 1) ^ 2) * (Real.exp (1 / ((i : ℝ) + 1)) - 1)) := by
          exact div_le_div_of_nonneg_left (by norm_num) hdenpos hdenle

private lemma counterexampleA : CounterexampleA15 := by
  refine ⟨aA, aA_pos, aA_limit, aA_diverges⟩

private noncomputable def aB (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma aB_pos (n : ℕ) : 0 < aB n := by
  unfold aB
  positivity

private lemma aB_ratio (n : ℕ) : aB (n + 1) / aB n < 1 := by
  unfold aB
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  field_simp [h1.ne', h2.ne']
  push_cast
  nlinarith

private lemma aB_diverges : ¬ Converges15 aB := by
  have hH : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1))
      atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  apply not_converges_of_atTop_le hH
  filter_upwards with n
  rfl

private lemma counterexampleB : CounterexampleB15 := by
  refine ⟨aB, aB_pos, aB_ratio, aB_diverges⟩

private lemma statementC : StatementC15 := by
  intro a b hlim
  by_contra h
  push Not at h
  obtain ⟨ha, hb⟩ := h
  have ha0 := tendsto_terms_zero ha
  have hb0 := tendsto_terms_zero hb
  have hmul : Tendsto (fun n : ℕ => a n * b n) atTop (𝓝 (0 : ℝ)) := by
    have h := ha0.mul hb0
    simpa using h
  have hzero : (1 : ℝ) = 0 := tendsto_nhds_unique hlim hmul
  norm_num at hzero

private noncomputable def aD (n : ℕ) : ℝ := (-1 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)

private lemma aD_summand (n : ℕ) :
    aD n = (-1 : ℝ) ^ n * (1 / Real.sqrt ((n : ℝ) + 1)) := by
  unfold aD
  ring

private lemma antitone_inv_sqrt :
    Antitone (fun n : ℕ => (1 : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
  intro m n hmn
  have hm : (0 : ℝ) < Real.sqrt ((m : ℝ) + 1) := by positivity
  have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have := Nat.add_le_add_right hmn 1
    exact_mod_cast this
  have hs : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt hle
  exact one_div_le_one_div_of_le hm hs

private lemma tendsto_inv_sqrt :
    Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
    simpa using h
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hcast
  have hinv := tendsto_inv_atTop_zero.comp hsqrt
  simpa [one_div, Function.comp_def] using hinv

private lemma aD_converges : Converges15 aD := by
  obtain ⟨l, hl⟩ := Antitone.tendsto_alternating_series_of_tendsto_zero
    antitone_inv_sqrt tendsto_inv_sqrt
  have hfun : (fun n : ℕ => (-1 : ℝ) ^ n * (1 / Real.sqrt ((n : ℝ) + 1))) =
      aD := by
    funext n
    exact (aD_summand n).symm
  rw [hfun] at hl
  refine ⟨l, ?_⟩
  unfold HasSum
  rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simpa [Function.comp_def] using hl

private noncomputable def bD (n : ℕ) : ℝ := -(aD n * aD (n + 1))

private lemma bD_formula (n : ℕ) :
    bD n = 1 / (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 2)) := by
  unfold bD aD
  have hs1 : Real.sqrt ((n : ℝ) + 1) ≠ 0 := by positivity
  have hs2 : Real.sqrt ((n : ℝ) + 2) ≠ 0 := by positivity
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
    rw [pow_succ]
    have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul]
      norm_num
    nlinarith
  have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  field_simp [hs1, hs2]
  nlinarith [hsign]

private lemma bD_ge_harmonic_term (n : ℕ) :
    (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) ≤ bD n := by
  rw [bD_formula]
  have h1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hs1pos : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := by positivity
  have hs2pos : (0 : ℝ) < Real.sqrt ((n : ℝ) + 2) := by positivity
  have hprod_sq : (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 2)) ^ 2 =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
  have hle_sq : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ (2 * ((n : ℝ) + 1)) ^ 2 := by
    nlinarith [h1pos, h2pos]
  have hle : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + 1) := by
    have hsqrt1 : Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
        Real.sqrt ((2 * ((n : ℝ) + 1)) ^ 2) := Real.sqrt_le_sqrt hle_sq
    have hsprod : Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 2) := by
      rw [Real.sqrt_mul (by positivity)]
    rw [hsprod, Real.sqrt_sq (by positivity)] at hsqrt1
    exact hsqrt1
  have hprodpos : 0 < Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 2) :=
    mul_pos hs1pos hs2pos
  calc (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) = 1 / (2 * ((n : ℝ) + 1)) := by
        field_simp [h1pos.ne']
    _ ≤ 1 / (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 2)) := by
      exact one_div_le_one_div_of_le hprodpos hle

private lemma bD_diverges : ¬ Converges15 bD := by
  have hH : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1))
      atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hB : Tendsto (fun n : ℕ =>
      (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)))
      atTop atTop := hH.const_mul_atTop (by norm_num)
  apply not_converges_of_atTop_le hB
  filter_upwards with n
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact bD_ge_harmonic_term i

private lemma counterexampleD : CounterexampleD15 := by
  refine ⟨aD, aD_converges, ?_⟩
  intro hconv
  have hneg : Converges15 bD := by
    unfold bD
    exact hconv.neg
  exact bD_diverges hneg

theorem p1_5 : p1_5_stmt := by
  unfold p1_5_stmt
  exact ⟨counterexampleA, counterexampleB, statementC, counterexampleD⟩

end

end awesome_exams.ma127.final.y2024_spring.p1_5
