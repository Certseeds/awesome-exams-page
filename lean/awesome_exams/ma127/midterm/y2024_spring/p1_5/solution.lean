module

public import awesome_exams.ma127.midterm.y2024_spring.p1_5.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_5

open Filter
open scoped Topology

@[expose] public section

private lemma conditional_of_tendsto {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l)) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine ⟨l, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simpa [Function.comp_def] using h

private lemma tendsto_partial_of_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := hf
  refine ⟨l, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hl
  simpa [Function.comp_def] using hl

private lemma tendsto_terms_zero_of_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    Tendsto f atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨l, hl⟩ := tendsto_partial_of_conditional hf
  have hshift : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 l) :=
    (tendsto_add_atTop_iff_nat 1).mpr hl
  have hdiff := hshift.sub hl
  have hfun : f =
      fun n : ℕ => (∑ i ∈ Finset.range (n + 1), f i) -
        (∑ i ∈ Finset.range n, f i) := by
    funext n
    rw [Finset.sum_range_succ]
    ring
  rw [hfun]
  simpa using hdiff

private lemma summable_unconditional_of_conditional_of_nonneg {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (h : Summable f (SummationFilter.conditional ℕ)) : Summable f := by
  rw [summable_iff_not_tendsto_nat_atTop_of_nonneg hf]
  intro htop
  obtain ⟨A, hA⟩ := h
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hA
  exact not_tendsto_nhds_of_tendsto_atTop htop A hA

private lemma sum_range_term15_4 (u : ℕ → ℝ) :
    ∀ N : ℕ, ∑ n ∈ Finset.range N, term15_4 u n =
      3 * (∑ n ∈ Finset.range N, u n) + 2 * u N - 2 * u 0 := by
  intro N
  induction N with
  | zero => simp [term15_4]
  | succ N ih =>
      calc
        ∑ n ∈ Finset.range (N + 1), term15_4 u n
            = ∑ n ∈ Finset.range N, term15_4 u n + term15_4 u N :=
                Finset.sum_range_succ _ _
        _ = (3 * (∑ n ∈ Finset.range N, u n) + 2 * u N - 2 * u 0) +
              term15_4 u N := by rw [ih]
        _ = 3 * (∑ n ∈ Finset.range (N + 1), u n) + 2 * u (N + 1) - 2 * u 0 := by
              rw [Finset.sum_range_succ]
              unfold term15_4
              ring

private lemma term15_4_always :
    ∀ u : ℕ → ℝ, condSum15 u →
      Summable (fun n : ℕ => term15_4 u n) (SummationFilter.conditional ℕ) := by
  intro u hu
  obtain ⟨l, hl⟩ := tendsto_partial_of_conditional hu
  have hu_zero : Tendsto u atTop (𝓝 (0 : ℝ)) := tendsto_terms_zero_of_conditional hu
  have h3 : Tendsto (fun N : ℕ => 3 * (∑ n ∈ Finset.range N, u n)) atTop (𝓝 (3 * l)) :=
    hl.const_mul 3
  have h2 : Tendsto (fun N : ℕ => 2 * u N) atTop (𝓝 (2 * 0)) :=
    hu_zero.const_mul 2
  have hsum : Tendsto
      (fun N : ℕ => 3 * (∑ n ∈ Finset.range N, u n) + 2 * u N - 2 * u 0)
      atTop (𝓝 (3 * l - 2 * u 0)) := by
    have h := (h3.add h2).sub_const (2 * u 0)
    simpa using h
  apply conditional_of_tendsto (l := 3 * l - 2 * u 0)
  have hfun : (fun N : ℕ => ∑ n ∈ Finset.range N, term15_4 u n) =
      fun N : ℕ => 3 * (∑ n ∈ Finset.range N, u n) + 2 * u N - 2 * u 0 := by
    funext N
    exact sum_range_term15_4 u N
  rw [hfun]
  exact hsum

private noncomputable def a15_1 (m : ℕ) : ℝ :=
  if m % 2 = 1 then 1 / Real.sqrt (((m / 2 + 1 : ℕ) : ℝ)) else 0

private noncomputable def u15_1 (n : ℕ) : ℝ :=
  if n % 2 = 0 then a15_1 (n / 2) else -a15_1 (n / 2)

private lemma u15_1_even (m : ℕ) : u15_1 (2 * m) = a15_1 m := by
  unfold u15_1
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  rw [ite_eq_left h1, h2]

private lemma u15_1_odd (m : ℕ) : u15_1 (2 * m + 1) = -a15_1 m := by
  unfold u15_1
  have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [ite_eq_right h1, h2]

private lemma a15_1_even (m : ℕ) : a15_1 (2 * m) = 0 := by
  unfold a15_1
  have h : (2 * m) % 2 ≠ 1 := by omega
  rw [ite_eq_right h]

private lemma a15_1_odd (m : ℕ) :
    a15_1 (2 * m + 1) = 1 / Real.sqrt (((m + 1 : ℕ) : ℝ)) := by
  unfold a15_1
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [ite_eq_left h1, h2]

private lemma a15_1_nonneg (m : ℕ) : 0 ≤ a15_1 m := by
  unfold a15_1
  by_cases h : m % 2 = 1
  · rw [ite_eq_left h]
    positivity
  · rw [ite_eq_right h]

private lemma sum_u15_1_even (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M), u15_1 k = 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
      have h2 : 2 * (M + 1) = 2 * M + 2 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        u15_1_even M, u15_1_odd M]
      ring

private lemma sum_u15_1_odd (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M + 1), u15_1 k = a15_1 M := by
  rw [Finset.sum_range_succ, sum_u15_1_even M, zero_add, u15_1_even M]

private lemma sum_u15_1_formula (N : ℕ) :
    ∑ k ∈ Finset.range N, u15_1 k =
      if N % 2 = 0 then 0 else a15_1 (N / 2) := by
  rcases (show N % 2 = 0 ∨ N % 2 = 1 by omega) with h | h
  · have hN : N = 2 * (N / 2) := by omega
    conv_lhs => rw [hN]
    rw [sum_u15_1_even]
    simp [h]
  · have hN : N = 2 * (N / 2) + 1 := by omega
    conv_lhs => rw [hN]
    rw [sum_u15_1_odd]
    simp [h]

private lemma tendsto_inv_sqrt_nat :
    Tendsto (fun k : ℕ => 1 / Real.sqrt (k : ℝ)) atTop (𝓝 (0 : ℝ)) := by
  have harg : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop (R := ℝ)
  have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)) atTop atTop := by
    have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp harg
    simpa [Function.comp_def, Real.sqrt_eq_rpow] using h
  have hinv := tendsto_inv_atTop_zero.comp hsqrt
  simpa [Function.comp_def, one_div] using hinv

private lemma tendsto_inv_sqrt_div_add :
    Tendsto (fun m : ℕ => 1 / Real.sqrt (((m / 2 + 1 : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ)) := by
  have hdiv : Tendsto (fun m : ℕ => m / 2 + 1) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (2 * b)] with m hm
    omega
  have h := tendsto_inv_sqrt_nat.comp hdiv
  simpa [Function.comp_def] using h

private lemma a15_1_tendsto_zero : Tendsto a15_1 atTop (𝓝 (0 : ℝ)) := by
  refine squeeze_zero (fun m => a15_1_nonneg m) (fun m => ?_) tendsto_inv_sqrt_div_add
  unfold a15_1
  by_cases h : m % 2 = 1
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    positivity

private lemma u15_1_partial_tendsto :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, u15_1 k) atTop (𝓝 (0 : ℝ)) := by
  have ha := a15_1_tendsto_zero
  have hhalf : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (2 * b)] with N hN
    omega
  have hcomp : Tendsto (fun N : ℕ => a15_1 (N / 2)) atTop (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def] using ha.comp hhalf
  refine squeeze_zero (fun N => ?_) (fun N => ?_) hcomp
  · rw [sum_u15_1_formula N]
    by_cases h : N % 2 = 0
    · simp [h]
    · simp only [ite_eq_right h]
      exact a15_1_nonneg _
  · rw [sum_u15_1_formula N]
    by_cases h : N % 2 = 0
    · simp only [ite_eq_left h]
      exact a15_1_nonneg _
    · simp only [ite_eq_right h]
      exact le_rfl

private lemma u15_1_condSum : condSum15 u15_1 := by
  unfold condSum15
  exact conditional_of_tendsto (f := u15_1) u15_1_partial_tendsto

private lemma term15_1_odd_eq (k : ℕ) :
    term15_1 u15_1 (2 * k + 1) = 1 / (((k / 2 + 1 : ℕ) : ℝ)) := by
  unfold term15_1
  rw [u15_1_odd k, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, u15_1_even (k + 1)]
  have hbase : (1 / Real.sqrt (((k / 2 + 1 : ℕ)) : ℝ)) ^ 2 =
      1 / (((k / 2 + 1 : ℕ)) : ℝ) := by
    rw [one_div, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (((k / 2 + 1 : ℕ)) : ℝ)),
      ← one_div]
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h
  · have hk : k = 2 * (k / 2) := by omega
    have h1 : a15_1 k = 0 := by rw [hk, a15_1_even]
    have h2 : a15_1 (k + 1) = 1 / Real.sqrt (((k / 2 + 1 : ℕ) : ℝ)) := by
      rw [show k + 1 = 2 * (k / 2) + 1 by omega, a15_1_odd]
    rw [h1, h2]
    simp only [neg_zero, zero_add]
    exact hbase
  · have hk : k = 2 * (k / 2) + 1 := by omega
    have h1 : a15_1 k = 1 / Real.sqrt (((k / 2 + 1 : ℕ) : ℝ)) := by
      rw [hk, a15_1_odd, show (2 * (k / 2) + 1) / 2 = k / 2 by omega]
    have h2 : a15_1 (k + 1) = 0 := by
      rw [show k + 1 = 2 * (k / 2 + 1) by omega, a15_1_even]
    rw [h1, h2]
    simp only [add_zero, neg_sq]
    exact hbase

private lemma term15_1_odd_lower (k : ℕ) :
    (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ term15_1 u15_1 (2 * k + 1) := by
  rw [term15_1_odd_eq k]
  have hpos : 0 < (((k / 2 + 1 : ℕ)) : ℝ) := by positivity
  have hnat : k / 2 + 1 ≤ k + 1 := by omega
  have hle : (((k / 2 + 1 : ℕ)) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  exact one_div_le_one_div_of_le hpos hle

private lemma term15_1_not_always :
    ¬ (∀ u : ℕ → ℝ, condSum15 u →
      Summable (fun n : ℕ => term15_1 u n) (SummationFilter.conditional ℕ)) := by
  intro h
  have hu := u15_1_condSum
  have hs := h u15_1 hu
  have hnonneg : ∀ n : ℕ, 0 ≤ term15_1 u15_1 n := by
    intro n
    unfold term15_1
    exact sq_nonneg _
  have hu_uncond := summable_unconditional_of_conditional_of_nonneg hnonneg hs
  have hodd : Summable (fun k : ℕ => term15_1 u15_1 (2 * k + 1)) := by
    have hi : Function.Injective (fun k : ℕ => 2 * k + 1) := by
      intro a b h
      dsimp at h
      omega
    exact hu_uncond.comp_injective hi
  have hlow : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le (fun k => by positivity)
      (fun k => term15_1_odd_lower k) hodd
  have hharm : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ)) :=
    (summable_nat_add_iff (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) 1).mp hlow
  exact Real.not_summable_one_div_natCast hharm

private noncomputable def b15_2 (n : ℕ) : ℝ :=
  1 / Real.sqrt (Real.log ((n : ℝ) + 2))

private noncomputable def u15_2 (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n / Real.sqrt (Real.log ((n : ℝ) + 2))

private lemma b15_2_tendsto_zero : Tendsto b15_2 atTop (𝓝 (0 : ℝ)) := by
  unfold b15_2
  have harg : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp harg
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (Real.log ((n : ℝ) + 2))) atTop atTop := by
    have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog
    simpa [Function.comp_def, Real.sqrt_eq_rpow] using h
  have hinv := tendsto_inv_atTop_zero.comp hsqrt
  simpa [Function.comp_def, one_div] using hinv

private lemma b15_2_antitone : Antitone b15_2 := by
  apply antitone_nat_of_succ_le
  intro n
  unfold b15_2
  have hargle : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 2 := by
    push_cast
    linarith
  have hlogpos : 0 < Real.log ((n : ℝ) + 2) :=
    Real.log_pos (by linarith [show (0 : ℝ) ≤ n by positivity])
  have hlogle : Real.log ((n : ℝ) + 2) ≤ Real.log (((n + 1 : ℕ) : ℝ) + 2) :=
    Real.log_le_log (by linarith) hargle
  have hsqrt_le : Real.sqrt (Real.log ((n : ℝ) + 2)) ≤
      Real.sqrt (Real.log (((n + 1 : ℕ) : ℝ) + 2)) := Real.sqrt_le_sqrt hlogle
  have hsqrtpos : 0 < Real.sqrt (Real.log ((n : ℝ) + 2)) := Real.sqrt_pos.mpr hlogpos
  exact one_div_le_one_div_of_le hsqrtpos hsqrt_le

private lemma u15_2_eq (n : ℕ) : u15_2 n = (-1 : ℝ) ^ n * b15_2 n := by
  unfold u15_2 b15_2
  rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]

private lemma u15_2_condSum : condSum15 u15_2 := by
  unfold condSum15
  obtain ⟨l, hl⟩ := b15_2_antitone.tendsto_alternating_series_of_tendsto_zero
    b15_2_tendsto_zero
  apply conditional_of_tendsto (f := u15_2) (l := l)
  have hfun : (fun N : ℕ => ∑ i ∈ Finset.range N, u15_2 i) =
      fun N : ℕ => ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * b15_2 i := by
    funext N
    apply Finset.sum_congr rfl
    intro i _
    exact u15_2_eq i
  rw [hfun]
  exact hl

private lemma term15_2_u15_2_eq (n : ℕ) :
    term15_2 u15_2 n =
      1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) := by
  unfold term15_2 u15_2
  have hlogpos : 0 < Real.log ((n : ℝ) + 2) :=
    Real.log_pos (by linarith [show (0 : ℝ) ≤ n by positivity])
  have hsign : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  rw [div_pow, hsign, Real.sq_sqrt hlogpos.le]
  have hmne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hmne, hlogpos.ne']

private noncomputable def b2_15 (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))

private lemma b2_15_arg_ge_two (n : ℕ) : (2 : ℝ) ≤ (n : ℝ) + 2 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private lemma b2_15_den_pos (n : ℕ) : 0 < ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  have hge := b2_15_arg_ge_two n
  have hlog : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  positivity

private lemma b2_15_pos (n : ℕ) : 0 < b2_15 n := by
  unfold b2_15
  exact one_div_pos.mpr (b2_15_den_pos n)

private lemma b2_15_nonneg (n : ℕ) : 0 ≤ b2_15 n := (b2_15_pos n).le

private lemma b2_15_antitone : Antitone b2_15 := by
  apply antitone_nat_of_succ_le
  intro n
  unfold b2_15
  have h1pos := b2_15_den_pos n
  have hargle : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 2 := by
    push_cast
    linarith
  have hlogpos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith [b2_15_arg_ge_two n])
  have hlogle : Real.log ((n : ℝ) + 2) ≤ Real.log (((n + 1 : ℕ) : ℝ) + 2) :=
    Real.log_le_log (by linarith [b2_15_arg_ge_two n]) hargle
  have hdenle : ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) ≤
      (((n + 1 : ℕ) : ℝ) + 2) * Real.log (((n + 1 : ℕ) : ℝ) + 2) := by
    have h1 : ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) ≤
        (((n + 1 : ℕ) : ℝ) + 2) * Real.log ((n : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hargle hlogpos.le
    have h2 : (((n + 1 : ℕ) : ℝ) + 2) * Real.log ((n : ℝ) + 2) ≤
        (((n + 1 : ℕ) : ℝ) + 2) * Real.log (((n + 1 : ℕ) : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hlogle (by linarith [b2_15_arg_ge_two n])
    exact le_trans h1 h2
  exact one_div_le_one_div_of_le h1pos hdenle

private lemma b2_15_mono_positive ⦃m n : ℕ⦄ (_hm : 0 < m) (hmn : m ≤ n) : b2_15 n ≤ b2_15 m :=
  b2_15_antitone hmn

private lemma b2_15_tendsto_zero : Tendsto b2_15 atTop (𝓝 (0 : ℝ)) := by
  have hcast0 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop (R := ℝ)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 hcast0
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hden : Tendsto (fun n : ℕ => ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) atTop atTop :=
    hcast.atTop_mul_atTop₀ hlog
  have hinv := Filter.Tendsto.inv_tendsto_atTop hden
  have hfun : b2_15 = fun n : ℕ => (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))⁻¹ := by
    funext n
    unfold b2_15
    rw [one_div]
  rw [hfun]
  exact hinv

private lemma cond_b2_15_lower (j : ℕ) (hj : 1 ≤ j) :
    (1 / (2 * Real.log 2)) * (1 / ((j : ℝ) + 1)) ≤ (2 : ℝ) ^ j * b2_15 (2 ^ j) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX2 : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
    simpa using h
  have hXpos : 0 < (2 : ℝ) ^ j := lt_of_lt_of_le (by norm_num) hX2
  have hfrac1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ j / ((2 : ℝ) ^ j + 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hlogX_pos : 0 < Real.log ((2 : ℝ) ^ j + 2) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((2 : ℝ) ^ j + 2) ≤ ((j : ℝ) + 1) * Real.log 2 := by
    have hXle : (2 : ℝ) ^ j + 2 ≤ (2 : ℝ) ^ (j + 1) := by
      rw [pow_succ]
      nlinarith
    have h1 : Real.log ((2 : ℝ) ^ j + 2) ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
      Real.log_le_log (by linarith) hXle
    have h2 : Real.log ((2 : ℝ) ^ (j + 1)) = ((j : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hfrac2 : 1 / (((j : ℝ) + 1) * Real.log 2) ≤ 1 / Real.log ((2 : ℝ) ^ j + 2) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact hlog_le
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hcalc : (1 / (2 * Real.log 2)) * (1 / ((j : ℝ) + 1)) =
      (1 / 2 : ℝ) * (1 / (((j : ℝ) + 1) * Real.log 2)) := by
    field_simp [hlog2.ne', hj1]
  calc (1 / (2 * Real.log 2)) * (1 / ((j : ℝ) + 1))
      = (1 / 2 : ℝ) * (1 / (((j : ℝ) + 1) * Real.log 2)) := hcalc
    _ ≤ ((2 : ℝ) ^ j / ((2 : ℝ) ^ j + 2)) *
          (1 / Real.log ((2 : ℝ) ^ j + 2)) :=
        mul_le_mul hfrac1 hfrac2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ j * b2_15 (2 ^ j) := by
        rw [b2_15]
        have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by
          push_cast
          ring
        rw [hcast]
        field_simp [hXpos.ne', hlogX_pos.ne']

private lemma condensed_b2_15_not_summable :
    ¬ Summable (fun k : ℕ => (2 : ℝ) ^ k * b2_15 (2 ^ k)) := by
  intro hcond
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hshift : Summable (fun k : ℕ => (2 : ℝ) ^ (k + 1) * b2_15 (2 ^ (k + 1))) :=
    (summable_nat_add_iff (f := fun k : ℕ => (2 : ℝ) ^ k * b2_15 (2 ^ k)) 1).mpr hcond
  have ha_le : ∀ k : ℕ, (1 / (2 * Real.log 2)) * (1 / ((k : ℝ) + 2)) ≤
      (2 : ℝ) ^ (k + 1) * b2_15 (2 ^ (k + 1)) := by
    intro k
    have h := cond_b2_15_lower (k + 1) (by omega)
    have hidx : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rwa [hidx] at h
  have ha_summ : Summable (fun k : ℕ => (1 / (2 * Real.log 2)) * (1 / ((k : ℝ) + 2))) :=
    Summable.of_nonneg_of_le (fun k => by positivity) ha_le hshift
  have hc_summ : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) := by
    have h := ha_summ.mul_left (2 * Real.log 2)
    refine h.congr ?_
    intro k
    field_simp [hlog2.ne']
  have hb_summ' : Summable (fun k : ℕ => (1 : ℝ) / ((((k + 1 : ℕ) : ℝ) + 1))) := by
    refine hc_summ.congr ?_
    intro k
    congr 1
    push_cast
    ring
  have hf_summ : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) 1).mp hb_summ'
  have hnot : ¬ Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n : ℕ => by positivity)).mpr
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact hnot hf_summ

private lemma b2_15_not_summable_unconditional : ¬ Summable b2_15 := by
  intro hb
  have hcond := (summable_condensed_iff_of_nonneg b2_15_nonneg b2_15_mono_positive).mpr hb
  exact condensed_b2_15_not_summable hcond

private lemma term15_2_u15_2_ge_b2 (n : ℕ) :
    b2_15 n ≤ term15_2 u15_2 n := by
  rw [term15_2_u15_2_eq n]
  unfold b2_15
  have hlogpos : 0 < Real.log ((n : ℝ) + 2) :=
    Real.log_pos (by linarith [show (0 : ℝ) ≤ n by positivity])
  have hdenpos1 : 0 < ((n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by positivity
  have hle : ((n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) ≤
      ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by push_cast; linarith
    exact mul_le_mul_of_nonneg_right hcast hlogpos.le
  exact one_div_le_one_div_of_le hdenpos1 hle

private lemma term15_2_not_always :
    ¬ (∀ u : ℕ → ℝ, condSum15 u →
      Summable (fun n : ℕ => term15_2 u n) (SummationFilter.conditional ℕ)) := by
  intro h
  have hu := u15_2_condSum
  have hs := h u15_2 hu
  have hnonneg : ∀ n : ℕ, 0 ≤ term15_2 u15_2 n := by
    intro n
    rw [term15_2_u15_2_eq n]
    have hlogpos : 0 < Real.log ((n : ℝ) + 2) :=
      Real.log_pos (by linarith [show (0 : ℝ) ≤ n by positivity])
    exact (one_div_pos.mpr (mul_pos (by positivity) hlogpos)).le
  have hu_uncond := summable_unconditional_of_conditional_of_nonneg hnonneg hs
  have hb2 : Summable b2_15 :=
    Summable.of_nonneg_of_le b2_15_nonneg (fun n => term15_2_u15_2_ge_b2 n) hu_uncond
  exact b2_15_not_summable_unconditional hb2

private noncomputable def u15_3 (n : ℕ) : ℝ :=
  if n % 2 = 0 then 1 / Real.sqrt (((n / 2 + 1 : ℕ) : ℝ))
  else -1 / Real.sqrt (((n / 2 + 1 : ℕ) : ℝ))

private lemma u15_3_even (m : ℕ) :
    u15_3 (2 * m) = 1 / Real.sqrt (((m + 1 : ℕ) : ℝ)) := by
  unfold u15_3
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  rw [ite_eq_left h1, h2]

private lemma u15_3_odd (m : ℕ) :
    u15_3 (2 * m + 1) = -1 / Real.sqrt (((m + 1 : ℕ) : ℝ)) := by
  unfold u15_3
  have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [ite_eq_right h1, h2]

private lemma sum_u15_3_even (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M), u15_3 k = 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
      have h2 : 2 * (M + 1) = 2 * M + 2 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        u15_3_even M, u15_3_odd M]
      ring

private lemma sum_u15_3_odd (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M + 1), u15_3 k =
      1 / Real.sqrt (((M + 1 : ℕ) : ℝ)) := by
  rw [Finset.sum_range_succ, sum_u15_3_even M, zero_add, u15_3_even M]

private lemma sum_u15_3_formula (N : ℕ) :
    ∑ k ∈ Finset.range N, u15_3 k =
      if N % 2 = 0 then 0 else 1 / Real.sqrt (((N / 2 + 1 : ℕ) : ℝ)) := by
  rcases (show N % 2 = 0 ∨ N % 2 = 1 by omega) with h | h
  · have hN : N = 2 * (N / 2) := by omega
    conv_lhs => rw [hN]
    rw [sum_u15_3_even]
    simp [h]
  · have hN : N = 2 * (N / 2) + 1 := by omega
    conv_lhs => rw [hN]
    rw [sum_u15_3_odd]
    simp [h]

private lemma tendsto_inv_sqrt_shift :
    Tendsto (fun m : ℕ => 1 / Real.sqrt (((m + 1 : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ)) := by
  have hn1 : Tendsto (fun m : ℕ => m + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun m : ℕ => m) (g := fun m : ℕ => m + 1)
      (fun m => by omega) tendsto_id
  have h := tendsto_inv_sqrt_nat.comp hn1
  simpa [Function.comp_def] using h

private lemma u15_3_partial_tendsto :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, u15_3 k) atTop (𝓝 (0 : ℝ)) := by
  have hhalf : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (2 * b)] with N hN
    omega
  have hcomp : Tendsto
      (fun N : ℕ => 1 / Real.sqrt (((N / 2 + 1 : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def] using tendsto_inv_sqrt_shift.comp hhalf
  refine squeeze_zero (fun N => ?_) (fun N => ?_) hcomp
  · rw [sum_u15_3_formula N]
    by_cases h : N % 2 = 0
    · simp [h]
    · simp only [ite_eq_right h]
      positivity
  · rw [sum_u15_3_formula N]
    by_cases h : N % 2 = 0
    · simp only [ite_eq_left h]
      positivity
    · simp only [ite_eq_right h]
      exact le_rfl

private lemma u15_3_condSum : condSum15 u15_3 := by
  unfold condSum15
  exact conditional_of_tendsto (f := u15_3) u15_3_partial_tendsto

private lemma term15_3_u15_3_eq (n : ℕ) :
    term15_3 u15_3 n = - (1 / ((n + 1 : ℕ) : ℝ)) := by
  unfold term15_3
  rw [u15_3_even n, u15_3_odd n]
  have hxpos : 0 < (((n + 1 : ℕ)) : ℝ) := by positivity
  have hsqrtpos : 0 < Real.sqrt (((n + 1 : ℕ)) : ℝ) := Real.sqrt_pos.mpr hxpos
  field_simp [hsqrtpos.ne', hxpos.ne']
  rw [Real.sq_sqrt hxpos.le]

private lemma term15_3_not_always :
    ¬ (∀ u : ℕ → ℝ, condSum15 u →
      Summable (fun n : ℕ => term15_3 u n) (SummationFilter.conditional ℕ)) := by
  intro h
  have hu := u15_3_condSum
  have hs := h u15_3 hu
  have hneg : Summable (fun n : ℕ => -term15_3 u15_3 n)
      (SummationFilter.conditional ℕ) := hs.neg
  have hpos_sum : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
      (SummationFilter.conditional ℕ) := by
    refine hneg.congr ?_
    intro n
    rw [term15_3_u15_3_eq n]
    ring
  have hu_uncond : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    summable_unconditional_of_conditional_of_nonneg (fun n => by positivity) hpos_sum
  have hharm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 1).mp hu_uncond
  exact Real.not_summable_one_div_natCast hharm

theorem p1_5 : p1_5_stmt := by
  unfold p1_5_stmt
  exact ⟨term15_1_not_always, term15_2_not_always, term15_3_not_always, term15_4_always⟩

end

end awesome_exams.ma127.midterm.y2024_spring.p1_5
