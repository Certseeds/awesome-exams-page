module

public import awesome_exams.ma127.final.y2019_spring.p2_1.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p2_1

open Filter
open scoped Topology

public section

private lemma conditional_of_tendsto {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l)) :
    Converges f := by
  unfold Converges
  refine ⟨l, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simpa [Function.comp_def] using h

private lemma tendsto_partial_of_conditional {f : ℕ → ℝ}
    (hf : Converges f) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l) := by
  unfold Converges at hf
  obtain ⟨l, hl⟩ := hf
  refine ⟨l, ?_⟩
  unfold HasSum at hl
  rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hl
  simpa [Function.comp_def] using hl

private lemma conditional_of_summable {f : ℕ → ℝ} (h : Summable f) :
    Converges f := by
  unfold Converges
  refine Summable.mono_filter (f := f)
    (L₁ := SummationFilter.conditional ℕ)
    (L₂ := SummationFilter.unconditional ℕ) h ?_
  simpa using (SummationFilter.le_atTop : (SummationFilter.conditional ℕ).filter ≤ atTop)

private lemma converges_termA : Converges (fun n : ℕ => termA (n + 1)) := by
  have hgeom : Summable (fun n : ℕ => ((n : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ n)) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2
      (r := (1 / 2 : ℝ)) (by norm_num)
    simpa using h
  have hshift : Summable
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ (n + 1))) := by
    have h := (summable_nat_add_iff
      (f := fun n : ℕ => ((n : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ n)) 1).mpr hgeom
    simpa [Nat.cast_add, Nat.cast_one] using h
  refine conditional_of_summable ?_
  apply hshift.congr
  intro n
  unfold termA
  push_cast
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, div_eq_mul_inv, ← inv_pow]

private lemma nat_rpow_inv_le_two (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ≤ 2 := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hklt : (k : ℕ) < 2 ^ k := Nat.lt_two_pow_self
  have hkle : (k : ℝ) ≤ ((2 : ℕ) ^ k : ℝ) := by
    have : k ≤ 2 ^ k := le_of_lt hklt
    exact_mod_cast this
  have hle := Real.rpow_le_rpow hkpos.le hkle (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  refine le_trans hle ?_
  rw [← Real.rpow_natCast]
  change ((2 : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)) ≤ 2
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hk1 : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hkpos.ne']
  rw [hk1, Real.rpow_one]

private lemma termB_ge (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / (2 * (k : ℝ)) ≤ termB k := by
  unfold termB
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hbound := nat_rpow_inv_le_two k hk
  have hprod : (k : ℝ) ^ (1 + 1 / (k : ℝ)) =
      (k : ℝ) * (k : ℝ) ^ (1 / (k : ℝ)) := by
    rw [Real.rpow_add hkpos, Real.rpow_one]
  have hdenle : (k : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ 2 * (k : ℝ) := by
    rw [hprod]
    nlinarith [hbound, hkpos]
  have hdenpos : 0 < (k : ℝ) ^ (1 + 1 / (k : ℝ)) := Real.rpow_pos_of_pos hkpos _
  exact one_div_le_one_div_of_le hdenpos hdenle

private lemma not_converges_termB :
    ¬ Converges (fun n : ℕ => termB (n + 1)) := by
  intro hconv
  obtain ⟨l, hl⟩ := tendsto_partial_of_conditional hconv
  have hlower : ∀ N : ℕ,
      (1 / 2 : ℝ) * (∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)) ≤
        ∑ n ∈ Finset.range N, termB (n + 1) := by
    intro N
    have hsum : ∑ n ∈ Finset.range N, (1 / (2 * ((n + 1 : ℕ) : ℝ))) ≤
        ∑ n ∈ Finset.range N, termB (n + 1) := by
      apply Finset.sum_le_sum
      intro n _
      exact termB_ge (n + 1) (Nat.succ_pos n)
    have hhalf : (1 / 2 : ℝ) * (∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)) =
        ∑ n ∈ Finset.range N, (1 / (2 * ((n + 1 : ℕ) : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      push_cast
      field_simp
    rw [hhalf]
    exact hsum
  have hharm : Tendsto (fun N : ℕ =>
      (1 / 2 : ℝ) * (∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hpart : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, termB (n + 1)) atTop atTop :=
    Filter.tendsto_atTop_mono hlower hharm
  exact not_tendsto_atTop_of_tendsto_nhds hl hpart

private lemma tendsto_log_div_sqrt :
    Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 (0 : ℝ)) := by
  have hlittle : Real.log =o[atTop] fun x : ℝ => x ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have h := hlittle.tendsto_div_nhds_zero
  simpa [Real.sqrt_eq_rpow] using h

private lemma converges_termC : Converges (fun n : ℕ => termC (n + 1)) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (Real.exp 2)
  let a : ℕ → ℝ := fun i =>
    Real.log ((K + i + 1 : ℕ) : ℝ) / Real.sqrt ((K + i + 1 : ℕ) : ℝ)
  have hcast : Tendsto (fun i : ℕ => ((K + i + 1 : ℕ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun i : ℕ => ((i + (K + 1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat (K + 1))
    refine h1.congr' ?_
    filter_upwards with i
    congr 1
    omega
  have ha_zero : Tendsto a atTop (𝓝 (0 : ℝ)) := by
    have hcomp := tendsto_log_div_sqrt.comp hcast
    refine hcomp.congr' ?_
    filter_upwards with i
    dsimp [a]
  have hanti : Antitone a := by
    apply antitone_nat_of_succ_le
    intro i
    have hx : Real.exp 2 ≤ ((K + i + 1 : ℕ) : ℝ) := by
      have hKi : K ≤ K + i + 1 := by omega
      exact le_trans hK (by exact_mod_cast hKi)
    have hy : Real.exp 2 ≤ ((K + (i + 1) + 1 : ℕ) : ℝ) := by
      have hKi : K ≤ K + (i + 1) + 1 := by omega
      exact le_trans hK (by exact_mod_cast hKi)
    have hxy : ((K + i + 1 : ℕ) : ℝ) ≤ ((K + (i + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show K + i + 1 ≤ K + (i + 1) + 1 by omega)
    have h := Real.log_div_sqrt_antitoneOn hx hy hxy
    simpa [a] using h
  obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero ha_zero
  let c : ℝ := (-1 : ℝ) ^ (K + 1)
  have htail : Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m, termC (K + i + 1))
      atTop (𝓝 (c * l)) := by
    have h1 := hl.const_mul c
    refine h1.congr' ?_
    filter_upwards with m
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold termC
    dsimp [a, c]
    rw [show K + i + 1 = (K + 1) + i by omega, pow_add]
    ring
  let P : ℕ → ℝ := fun M => ∑ n ∈ Finset.range M, termC (n + 1)
  have hshift : Tendsto
      (fun M : ℕ => P K + ∑ i ∈ Finset.range (M - K), termC (K + i + 1))
      atTop (𝓝 (P K + c * l)) := by
    exact tendsto_const_nhds.add (htail.comp (Filter.tendsto_sub_atTop_nat K))
  have hEq : ∀ᶠ M : ℕ in atTop,
      P M = P K + ∑ i ∈ Finset.range (M - K), termC (K + i + 1) := by
    filter_upwards [Filter.eventually_ge_atTop K] with M hM
    have hMadd : K + (M - K) = M := Nat.add_sub_of_le hM
    dsimp [P]
    conv_lhs => rw [← hMadd]
    rw [Finset.sum_range_add]
  have hP : Tendsto P atTop (𝓝 (P K + c * l)) := by
    refine hshift.congr' ?_
    filter_upwards [hEq] with M hM
    exact hM.symm
  exact conditional_of_tendsto hP

private lemma norm_termD_le (k : ℕ) : ‖termD k‖ ≤ (5 / 6 : ℝ) ^ k := by
  rw [Real.norm_eq_abs]
  unfold termD
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨m, rfl⟩ := he
    have h1 : (-1 : ℝ) ^ (m + m) = 1 := by
      rw [show m + m = 2 * m by omega, pow_mul]
      norm_num
    rw [h1]
    have hbase : (3 : ℝ) + 1 * 2 = 5 := by norm_num
    rw [hbase, one_mul, div_pow]
    rw [abs_of_nonneg (by positivity)]
  · obtain ⟨m, rfl⟩ := ho
    have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [h1]
    have hbase : (3 : ℝ) + (-1) * 2 = 1 := by norm_num
    rw [hbase, one_pow, mul_one]
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    rw [show (5 / 6 : ℝ) ^ (2 * m + 1) =
      (5 : ℝ) ^ (2 * m + 1) / (6 : ℝ) ^ (2 * m + 1) by rw [div_pow]]
    rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (6 : ℝ) ^ (2 * m + 1))]
    exact one_le_pow₀ (by norm_num)

private lemma converges_termD : Converges (fun n : ℕ => termD (n + 1)) := by
  have hgeom : Summable (fun n : ℕ => (5 / 6 : ℝ) ^ (n + 1)) := by
    have h0 : Summable (fun n : ℕ => (5 / 6 : ℝ) ^ n) := by
      have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0
        (r := (5 / 6 : ℝ)) (by norm_num)
      simpa using this
    exact (summable_nat_add_iff (f := fun n : ℕ => (5 / 6 : ℝ) ^ n) 1).mpr h0
  refine conditional_of_summable ?_
  refine Summable.of_norm_bounded hgeom ?_
  intro n
  exact norm_termD_le (n + 1)

theorem p2_1 : p2_1_stmt := by
  unfold p2_1_stmt
  exact ⟨converges_termA, not_converges_termB, converges_termC, converges_termD⟩

end

end awesome_exams.ma127.final.y2019_spring.p2_1
