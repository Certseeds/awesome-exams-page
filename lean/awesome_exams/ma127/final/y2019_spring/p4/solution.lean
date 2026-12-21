module

public import awesome_exams.ma127.final.y2019_spring.p4.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p4

open Filter
open scoped Topology

public section

private lemma conditional_of_tendsto {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l)) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine ⟨l, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simpa [Function.comp_def] using h

private lemma tendsto_terms_zero_of_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    Tendsto f atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨l, hl⟩ := hf
  unfold HasSum at hl
  rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hl
  have hpartial : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l) := by
    simpa [Function.comp_def] using hl
  have hshift : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 l) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hpartial
  have hdiff := hshift.sub hpartial
  have hfun : f =
      fun n : ℕ => (∑ i ∈ Finset.range (n + 1), f i) -
        (∑ i ∈ Finset.range n, f i) := by
    funext n
    rw [Finset.sum_range_succ]
    ring
  rw [hfun]
  simpa using hdiff

private lemma conditional_of_summable {f : ℕ → ℝ} (h : Summable f) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine Summable.mono_filter (f := f)
    (L₁ := SummationFilter.conditional ℕ)
    (L₂ := SummationFilter.unconditional ℕ) h ?_
  simpa using (SummationFilter.le_atTop : (SummationFilter.conditional ℕ).filter ≤ atTop)

private lemma conditional_of_summable_abs {f : ℕ → ℝ}
    (h : Summable (fun n => |f n|)) :
    Summable f (SummationFilter.conditional ℕ) := by
  have hu : Summable f := by
    refine Summable.of_norm_bounded h ?_
    intro n
    rw [Real.norm_eq_abs]
  exact conditional_of_summable hu

private noncomputable def b4 (n : ℕ) : ℝ :=
  1 / (Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ))

private lemma b4_antitone : Antitone b4 := by
  apply antitone_nat_of_succ_le
  intro n
  unfold b4
  have hkpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have h1pos : 0 < Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) :=
    Real.sqrt_pos.mpr (by positivity)
  have h2pos : 0 < Real.log ((n + 2 : ℕ) : ℝ) := by
    exact Real.log_pos (by exact_mod_cast (show 1 < n + 2 by omega))
  have h1le : Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) ≤
      Real.sqrt ((((n + 1) + 2 : ℕ) : ℝ) + 9012) := by
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have h2le : Real.log ((n + 2 : ℕ) : ℝ) ≤ Real.log ((((n + 1) + 2 : ℕ) : ℝ)) := by
    apply Real.log_le_log
    · positivity
    · push_cast
      linarith
  have hDpos : 0 < Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ) :=
    mul_pos h1pos h2pos
  have hDle : Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ) ≤
      Real.sqrt ((((n + 1) + 2 : ℕ) : ℝ) + 9012) *
        Real.log ((((n + 1) + 2 : ℕ) : ℝ)) := by
    calc
      Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ)
          ≤ Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) *
              Real.log ((((n + 1) + 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2le h1pos.le
      _ ≤ Real.sqrt ((((n + 1) + 2 : ℕ) : ℝ) + 9012) *
              Real.log ((((n + 1) + 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h1le (le_of_lt (h2pos.trans_le h2le))
  exact one_div_le_one_div_of_le hDpos hDle

private lemma b4_tendsto_zero : Tendsto b4 atTop (𝓝 (0 : ℝ)) := by
  have hcast : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h
  have harg : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ) + 9012) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (9012 : ℝ) hcast
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp harg
  have hlog : Tendsto (fun n : ℕ => Real.log ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hD := hsqrt.atTop_mul_atTop₀ hlog
  have hinv := Filter.Tendsto.inv_tendsto_atTop hD
  unfold b4
  have hfun : (fun n : ℕ => 1 / (Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) *
      Real.log ((n + 2 : ℕ) : ℝ))) =
      fun n : ℕ => (Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) *
        Real.log ((n + 2 : ℕ) : ℝ))⁻¹ := by
    funext n
    rw [one_div]
  rw [hfun]
  exact hinv



private lemma term4_add_one (t : ℝ) (k : ℕ) :
    term4 (t + 1) k = (-1 : ℝ) ^ k * t ^ (2 * k + 1) /
      (Real.sqrt ((k : ℝ) + 9012) * Real.log (k : ℝ)) := by
  unfold term4
  have h : (t + 1) - 1 = t := by ring
  rw [h]

private lemma term4_two (n : ℕ) : term4 2 (n + 2) = (-1 : ℝ) ^ n * b4 n := by
  have hpow : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by
    rw [pow_add]
    norm_num
  have hD : (Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ)) =
      (Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ)) := rfl
  unfold term4 b4
  rw [hpow]
  have hbase : (2 : ℝ) - 1 = 1 := by norm_num
  rw [hbase, one_pow, mul_one, div_eq_mul_inv, one_div]

private lemma term4_zero (n : ℕ) : term4 0 (n + 2) = -((-1 : ℝ) ^ n * b4 n) := by
  have hpow : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by
    rw [pow_add]
    norm_num
  have hodd : (-1 : ℝ) ^ (2 * (n + 2) + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  unfold term4 b4
  have hbase : (0 : ℝ) - 1 = -1 := by norm_num
  rw [hbase, hodd, hpow]
  rw [div_eq_mul_inv, one_div]
  ring

private lemma alternating_b4_converges :
    ∃ l : ℝ, Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * b4 i)
      atTop (𝓝 l) :=
  b4_antitone.tendsto_alternating_series_of_tendsto_zero b4_tendsto_zero

private lemma summable_series4_two : series4 2 := by
  obtain ⟨l, hl⟩ := alternating_b4_converges
  unfold series4
  refine conditional_of_tendsto (l := l) ?_
  have hS : (fun N : ℕ => ∑ i ∈ Finset.range N, term4 2 (i + 2)) =
      fun N : ℕ => ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * b4 i := by
    funext N
    exact Finset.sum_congr rfl (fun i _ => term4_two i)
  rw [hS]
  exact hl

private lemma summable_series4_zero : series4 0 := by
  obtain ⟨l, hl⟩ := alternating_b4_converges
  unfold series4
  refine conditional_of_tendsto (l := -l) ?_
  have hS : (fun N : ℕ => ∑ i ∈ Finset.range N, term4 0 (i + 2)) =
      fun N : ℕ => -(∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * b4 i) := by
    funext N
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact term4_zero i
  rw [hS]
  simpa using hl.neg



private lemma D4_pos (k : ℕ) (hk : 2 ≤ k) :
    0 < Real.sqrt ((k : ℝ) + 9012) * Real.log (k : ℝ) := by
  apply mul_pos
  · exact Real.sqrt_pos.mpr (by positivity)
  · exact Real.log_pos (by exact_mod_cast (show 1 < k by omega))

private lemma abs_term4_le (t : ℝ) (ht : |t| < 1) (n : ℕ) :
    |term4 (t + 1) (n + 2)| ≤ (|t| ^ 2) ^ n / Real.log 2 := by
  have hDpos : 0 < Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ) := by
    apply mul_pos
    · exact Real.sqrt_pos.mpr (by positivity)
    · exact Real.log_pos (by exact_mod_cast (show 1 < n + 2 by omega))
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_ge1 : 1 ≤ Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) := by
    rw [Real.one_le_sqrt]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    linarith
  have hlog_ge : Real.log 2 ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
    apply Real.log_le_log (by norm_num)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    linarith
  have hlog_nonneg : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 2 by omega))
  have hDge : Real.log 2 ≤ Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) *
      Real.log ((n + 2 : ℕ) : ℝ) := by
    calc
      Real.log 2 ≤ 1 * Real.log ((n + 2 : ℕ) : ℝ) := by
        rw [one_mul]
        exact hlog_ge
      _ ≤ Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) *
            Real.log ((n + 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_ge1 hlog_nonneg
  have habs : |term4 (t + 1) (n + 2)| =
      |t| ^ (2 * (n + 2) + 1) /
        (Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ)) := by
    rw [term4_add_one]
    rw [abs_div, abs_mul, abs_pow (-1 : ℝ), abs_pow t, abs_of_pos hDpos]
    have hnegabs : |(-1 : ℝ)| = 1 := by norm_num
    rw [hnegabs, one_pow, one_mul]
  rw [habs]
  have hpow : |t| ^ (2 * (n + 2) + 1) = |t| ^ 5 * (|t| ^ 2) ^ n := by
    rw [show 2 * (n + 2) + 1 = 5 + 2 * n by omega, pow_add, pow_mul]
  have ht5le : |t| ^ 5 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg t) ht.le 5
    simpa using h
  have hnum_le : |t| ^ (2 * (n + 2) + 1) ≤ (|t| ^ 2) ^ n := by
    rw [hpow]
    have hrnonneg : 0 ≤ (|t| ^ 2) ^ n := by positivity
    calc
      |t| ^ 5 * (|t| ^ 2) ^ n ≤ 1 * (|t| ^ 2) ^ n :=
        mul_le_mul_of_nonneg_right ht5le hrnonneg
      _ = (|t| ^ 2) ^ n := one_mul _
  calc
    |t| ^ (2 * (n + 2) + 1) /
        (Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ))
        ≤ (|t| ^ 2) ^ n /
            (Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le hDpos.le
    _ ≤ (|t| ^ 2) ^ n / Real.log 2 :=
          div_le_div_of_nonneg_left (by positivity) hlog2pos hDge

private lemma absSeries4_of_abs_lt_one (t : ℝ) (ht : |t| < 1) :
    absSeries4 (t + 1) := by
  unfold absSeries4
  have hsq : (|t| ^ 2) < 1 := by
    have hn : 0 ≤ |t| := abs_nonneg t
    nlinarith [ht, hn]
  have hgeom0 : Summable (fun n : ℕ => (|t| ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg |t|) hsq
  have hgeom : Summable (fun n : ℕ => (|t| ^ 2) ^ n / Real.log 2) := by
    have h := hgeom0.mul_left (1 / Real.log 2)
    convert h using 1
    funext n
    ring
  refine Summable.of_norm_bounded hgeom ?_
  intro n
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_term4_le t ht n

private lemma series4_of_abs_lt_one (t : ℝ) (ht : |t| < 1) : series4 (t + 1) := by
  unfold series4
  have h := absSeries4_of_abs_lt_one t ht
  unfold absSeries4 at h
  refine conditional_of_summable ?_
  refine Summable.of_norm_bounded h ?_
  intro n
  rw [Real.norm_eq_abs]

private lemma D4_le_sq {k : ℕ} (hk : 100 ≤ k) :
    Real.sqrt ((k : ℝ) + 9012) * Real.log (k : ℝ) ≤ (k : ℝ) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hsqrt_le : Real.sqrt ((k : ℝ) + 9012) ≤ (k : ℝ) := by
    calc
      Real.sqrt ((k : ℝ) + 9012) ≤ Real.sqrt ((k : ℝ) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have hk' : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      _ = (k : ℝ) := Real.sqrt_sq (le_of_lt hkpos)
  have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) := Real.log_le_self (le_of_lt hkpos)
  have hlog_nonneg : 0 ≤ Real.log (k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  calc
    Real.sqrt ((k : ℝ) + 9012) * Real.log (k : ℝ)
        ≤ (k : ℝ) * (k : ℝ) :=
          mul_le_mul hsqrt_le hlog_le hlog_nonneg (le_of_lt hkpos)
    _ = (k : ℝ) ^ 2 := by ring

private lemma not_series4_of_one_lt_abs (t : ℝ) (ht : 1 < |t|) :
    ¬ series4 (t + 1) := by
  intro hser
  have hzero : Tendsto (fun n : ℕ => term4 (t + 1) (n + 2)) atTop (𝓝 0) := by
    apply tendsto_terms_zero_of_conditional
    simpa [series4] using hser
  have hnormzero : Tendsto (fun n : ℕ => ‖term4 (t + 1) (n + 2)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa using hzero.norm
  have ht2 : 1 < |t| ^ 2 := by
    have hn : 1 ≤ |t| := le_of_lt ht
    nlinarith [ht, abs_nonneg t]
  obtain ⟨q, hq1, hqt⟩ := exists_between ht2
  have hqpos : 0 < q := by linarith
  have hbase : 1 < |t| ^ 2 / q := by
    rw [one_lt_div hqpos]
    exact hqt
  have ht5pos : 0 < |t| ^ 5 := pow_pos (by linarith) 5
  have hgeom_tend : Tendsto (fun n : ℕ => |t| ^ 5 * (|t| ^ 2 / q) ^ n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ht5pos (tendsto_pow_atTop_atTop_of_one_lt hbase)
  have hrat : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2) / q ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 hq1
  have hev_rat : ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) ^ 2 ≤ q ^ n := by
    have hlt := hrat.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hlt] with n hn
    have hqpow : 0 < q ^ n := pow_pos hqpos n
    rw [div_lt_iff₀ hqpow] at hn
    nlinarith
  have hev_D : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ) ≤ q ^ n := by
    filter_upwards [hev_rat, Filter.eventually_ge_atTop 98] with n hn hk
    have h1 := D4_le_sq (k := n + 2) (by omega)
    have h2 : ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hkR : (98 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      push_cast
      nlinarith
    linarith
  rw [Filter.eventually_atTop] at hev_D
  obtain ⟨N, hN⟩ := hev_D
  have hnormTop : Tendsto (fun n : ℕ => ‖term4 (t + 1) (n + 2)‖) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N1, hN1⟩ := tendsto_atTop_atTop.mp hgeom_tend B
    refine ⟨max N N1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_of_max_le_left hn
    have hn1 : N1 ≤ n := le_of_max_le_right hn
    have hDle : Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ) ≤
        q ^ n := hN n hnN
    have hDpos := D4_pos (n + 2) (by omega)
    have hpow : |t| ^ (2 * (n + 2) + 1) = |t| ^ 5 * (|t| ^ 2) ^ n := by
      rw [show 2 * (n + 2) + 1 = 5 + 2 * n by omega, pow_add, pow_mul]
    have habs_eq : |term4 (t + 1) (n + 2)| =
        |t| ^ (2 * (n + 2) + 1) /
          (Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ)) := by
      rw [term4_add_one]
      rw [abs_div, abs_mul, abs_pow (-1 : ℝ), abs_pow t, abs_of_pos hDpos]
      have hnegabs : |(-1 : ℝ)| = 1 := by norm_num
      rw [hnegabs, one_pow, one_mul]
    have hqpowpos : 0 < q ^ n := pow_pos hqpos n
    have hlow : |t| ^ 5 * (|t| ^ 2 / q) ^ n ≤ |term4 (t + 1) (n + 2)| := by
      rw [habs_eq, hpow, div_pow]
      have hA : (|t| ^ 2) ^ n / q ^ n ≤ (|t| ^ 2) ^ n /
          (Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hDpos hDle
      calc
        |t| ^ 5 * ((|t| ^ 2) ^ n / q ^ n)
            ≤ |t| ^ 5 * ((|t| ^ 2) ^ n /
                (Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hA (by positivity)
        _ = |t| ^ 5 * (|t| ^ 2) ^ n /
              (Real.sqrt (((n + 2 : ℕ) : ℝ) + 9012) * Real.log ((n + 2 : ℕ) : ℝ)) := by ring
    have hB : B ≤ |term4 (t + 1) (n + 2)| := le_trans (hN1 n hn1) hlow
    simpa [Real.norm_eq_abs] using hB
  exact not_tendsto_atTop_of_tendsto_nhds hnormzero hnormTop



private lemma D4_le_mul {k : ℕ} (hk : 9012 ≤ k) :
    Real.sqrt ((k : ℝ) + 9012) * Real.log (k : ℝ) ≤ 2 * Real.sqrt 2 * (k : ℝ) := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkR : (9012 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_le : Real.sqrt ((k : ℝ) + 9012) ≤ Real.sqrt 2 * Real.sqrt (k : ℝ) := by
    calc
      Real.sqrt ((k : ℝ) + 9012) ≤ Real.sqrt (2 * (k : ℝ)) := by
        apply Real.sqrt_le_sqrt
        linarith
      _ = Real.sqrt 2 * Real.sqrt (k : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    have h := Real.log_le_rpow_div (x := (k : ℝ)) hkpos.le (by norm_num : (0 : ℝ) < 1 / 2)
    have hrpow : (k : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (k : ℝ) :=
      (Real.sqrt_eq_rpow (k : ℝ)).symm
    rw [hrpow] at h
    have hdiv : Real.sqrt (k : ℝ) / (1 / 2 : ℝ) = 2 * Real.sqrt (k : ℝ) := by
      field_simp
    rwa [hdiv] at h
  have hlog_nonneg : 0 ≤ Real.log (k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  calc
    Real.sqrt ((k : ℝ) + 9012) * Real.log (k : ℝ)
        ≤ (Real.sqrt 2 * Real.sqrt (k : ℝ)) * (2 * Real.sqrt (k : ℝ)) :=
          mul_le_mul hsqrt_le hlog_le hlog_nonneg (by positivity)
    _ = 2 * Real.sqrt 2 * (Real.sqrt (k : ℝ)) ^ 2 := by ring
    _ = 2 * Real.sqrt 2 * (k : ℝ) := by
      rw [Real.sq_sqrt (le_of_lt hkpos)]

private lemma b4_pos (n : ℕ) : 0 < b4 n := by
  unfold b4
  exact one_div_pos.mpr (D4_pos (n + 2) (by omega))

private lemma b4_tail_ge (n : ℕ) :
    b4 (n + 9010) ≥ (1 / (2 * Real.sqrt 2 * 9012)) * (1 / ((n : ℝ) + 1)) := by
  have hk : 9012 ≤ (n + 9010) + 2 := by omega
  have hDle : Real.sqrt ((((n + 9010) + 2 : ℕ) : ℝ) + 9012) *
      Real.log ((((n + 9010) + 2 : ℕ) : ℝ)) ≤
        2 * Real.sqrt 2 * ((((n + 9010) + 2 : ℕ) : ℝ)) := D4_le_mul hk
  have hDpos := D4_pos ((n + 9010) + 2) (by omega)
  have hr1 : 1 / (2 * Real.sqrt 2 * ((((n + 9010) + 2 : ℕ) : ℝ))) ≤
      1 / (Real.sqrt ((((n + 9010) + 2 : ℕ) : ℝ) + 9012) *
        Real.log ((((n + 9010) + 2 : ℕ) : ℝ))) :=
    one_div_le_one_div_of_le hDpos hDle
  have hk_le : ((((n + 9010) + 2 : ℕ) : ℝ)) ≤ 9012 * ((n : ℝ) + 1) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    linarith
  have h2sqrtpos : 0 < 2 * Real.sqrt 2 := by positivity
  have hr2 : 1 / (2 * Real.sqrt 2 * 9012 * ((n : ℝ) + 1)) ≤
      1 / (2 * Real.sqrt 2 * ((((n + 9010) + 2 : ℕ) : ℝ))) := by
    apply one_div_le_one_div_of_le
    · positivity
    · calc
        2 * Real.sqrt 2 * ((((n + 9010) + 2 : ℕ) : ℝ))
            ≤ 2 * Real.sqrt 2 * (9012 * ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hk_le h2sqrtpos.le
        _ = 2 * Real.sqrt 2 * 9012 * ((n : ℝ) + 1) := by ring
  have h_eq : (1 / (2 * Real.sqrt 2 * 9012)) * (1 / ((n : ℝ) + 1)) =
      1 / (2 * Real.sqrt 2 * 9012 * ((n : ℝ) + 1)) := by
    field_simp
  rw [h_eq]
  unfold b4
  exact le_trans hr2 hr1

private lemma not_summable_b4 : ¬ Summable b4 := by
  intro h
  have hshift : Summable (fun n : ℕ => b4 (n + 9010)) :=
    (summable_nat_add_iff (f := b4) 9010).mpr h
  have hnonneg : ∀ n : ℕ, 0 ≤ b4 (n + 9010) := fun n => le_of_lt (b4_pos (n + 9010))
  have hcpos : 0 < 1 / (2 * Real.sqrt 2 * 9012) := by positivity
  have hlow : ∀ N : ℕ,
      (1 / (2 * Real.sqrt 2 * 9012)) * (∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) ≤
        ∑ n ∈ Finset.range N, b4 (n + 9010) := by
    intro N
    have hsum := Finset.sum_le_sum (s := Finset.range N)
      (fun n _ => b4_tail_ge n)
    simpa [Finset.mul_sum] using hsum
  have hharm : Tendsto (fun N : ℕ =>
      (1 / (2 * Real.sqrt 2 * 9012)) *
        (∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hcpos
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hpart : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, b4 (n + 9010)) atTop atTop :=
    Filter.tendsto_atTop_mono hlow hharm
  exact ((summable_iff_not_tendsto_nat_atTop_of_nonneg hnonneg).mp hshift) hpart



private lemma not_absSeries4_zero : ¬ absSeries4 0 := by
  intro h
  unfold absSeries4 at h
  apply not_summable_b4
  refine h.congr ?_
  intro n
  rw [term4_zero, abs_neg, abs_mul, abs_pow]
  have hneg : |(-1 : ℝ)| = 1 := by norm_num
  rw [hneg, one_pow, one_mul, abs_of_pos (b4_pos n)]

private lemma not_absSeries4_two : ¬ absSeries4 2 := by
  intro h
  unfold absSeries4 at h
  apply not_summable_b4
  refine h.congr ?_
  intro n
  rw [term4_two, abs_mul, abs_pow]
  have hneg : |(-1 : ℝ)| = 1 := by norm_num
  rw [hneg, one_pow, one_mul, abs_of_pos (b4_pos n)]

private lemma series4_iff_abs_le_one (x : ℝ) :
    series4 x ↔ |x - 1| ≤ 1 := by
  constructor
  · intro hx
    by_contra hnot
    have hgt : 1 < |x - 1| := lt_of_not_ge hnot
    have hx' : series4 ((x - 1) + 1) := by simpa using hx
    exact not_series4_of_one_lt_abs (x - 1) hgt hx'
  · intro hle
    let t : ℝ := x - 1
    have hxt : x = t + 1 := by
      dsimp [t]
      ring
    rw [hxt]
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact series4_of_abs_lt_one t hlt
    · have hsq : t ^ 2 = (1 : ℝ) ^ 2 := by
        rw [← sq_abs t, heq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with ht | ht
      · have : t + 1 = 2 := by linarith
        rw [this]
        exact summable_series4_two
      · have : t + 1 = 0 := by linarith
        rw [this]
        exact summable_series4_zero

private lemma absSeries4_iff_abs_lt_one (x : ℝ) :
    absSeries4 x ↔ |x - 1| < 1 := by
  constructor
  · intro hx
    unfold absSeries4 at hx
    have hser : series4 x := conditional_of_summable_abs hx
    have hle : |x - 1| ≤ 1 := (series4_iff_abs_le_one x).mp hser
    by_contra hnot
    have heq : |x - 1| = 1 := le_antisymm hle (le_of_not_gt hnot)
    have hsq : (x - 1) ^ 2 = (1 : ℝ) ^ 2 := by
      rw [← sq_abs (x - 1), heq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · have hx2 : x = 2 := by linarith
      exact not_absSeries4_two (by unfold absSeries4; simpa [hx2] using hx)
    · have hx0 : x = 0 := by linarith
      exact not_absSeries4_zero (by unfold absSeries4; simpa [hx0] using hx)
  · intro hlt
    have hx' : absSeries4 ((x - 1) + 1) := absSeries4_of_abs_lt_one (x - 1) hlt
    simpa using hx'

theorem p4_1 : p4_1_stmt := by
  intro x
  rw [series4_iff_abs_le_one]
  rw [abs_le]
  constructor
  · intro h
    constructor <;> linarith [h.1, h.2]
  · intro h
    constructor <;> linarith [h.1, h.2]

theorem p4_2 : p4_2_stmt := by
  unfold p4_2_stmt
  constructor
  · intro x
    rw [absSeries4_iff_abs_lt_one]
    rw [abs_lt]
    constructor
    · intro h
      constructor <;> linarith [h.1, h.2]
    · intro h
      constructor <;> linarith [h.1, h.2]
  · intro x
    constructor
    · rintro ⟨hser, hnabs⟩
      have hle : |x - 1| ≤ 1 := (series4_iff_abs_le_one x).mp hser
      have hnotlt : ¬ |x - 1| < 1 := fun hlt =>
        hnabs ((absSeries4_iff_abs_lt_one x).mpr hlt)
      have heq : |x - 1| = 1 := le_antisymm hle (le_of_not_gt hnotlt)
      have hsq : (x - 1) ^ 2 = (1 : ℝ) ^ 2 := by
        rw [← sq_abs (x - 1), heq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · right
        linarith
      · left
        linarith
    · rintro (hx | hx)
      · subst hx
        exact ⟨summable_series4_zero, not_absSeries4_zero⟩
      · subst hx
        exact ⟨summable_series4_two, not_absSeries4_two⟩

theorem p4 : p4_stmt := by
  unfold p4_stmt
  exact ⟨p4_1, p4_2⟩

end

end awesome_exams.ma127.final.y2019_spring.p4
