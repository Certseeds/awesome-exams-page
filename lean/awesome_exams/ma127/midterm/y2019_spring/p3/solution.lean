module

public import awesome_exams.ma127.midterm.y2019_spring.p3.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p3

open Filter
open scoped Topology

@[expose] public section

private lemma hasSum_conditional_iff_range {f : ℕ → ℝ} {l : ℝ} :
    HasSum f l (SummationFilter.conditional ℕ) ↔
      Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simp [Function.comp_def]

private lemma tendsto_partial_of_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := hf
  exact ⟨l, hasSum_conditional_iff_range.mp hl⟩

private lemma summable_conditional_of_partial {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l)) :
    Summable f (SummationFilter.conditional ℕ) :=
  ⟨l, hasSum_conditional_iff_range.mpr h⟩

private lemma tendsto_terms_zero_of_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    Tendsto f atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨l, hl⟩ := tendsto_partial_of_conditional hf
  have hshift : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 l) :=
    (tendsto_add_atTop_iff_nat 1).mpr hl
  have hdiff := hshift.sub hl
  have hfun : (fun n : ℕ => f n) =
      fun n : ℕ => (∑ i ∈ Finset.range (n + 1), f i) -
        (∑ i ∈ Finset.range n, f i) := by
    funext n
    rw [Finset.sum_range_succ]
    ring
  change Tendsto (fun n : ℕ => f n) atTop (𝓝 (0 : ℝ))
  rw [hfun]
  simpa using hdiff

private lemma term31_bound (m : ℕ) (hm : 1 ≤ m) :
    ‖term31 m‖ ≤ Real.exp (-(m : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbase0 : 0 ≤ 1 - 1 / (m : ℝ) := by
    have hle : (1 : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hmpos]
      exact_mod_cast hm
    linarith
  have hbase_le : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
    have h := Real.add_one_le_exp (-(1 / (m : ℝ)))
    linarith
  have hpow := pow_le_pow_left₀ hbase0 hbase_le (m ^ 2)
  have hexp_eq : (Real.exp (-(1 / (m : ℝ)))) ^ (m ^ 2) = Real.exp (-(m : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hm0 : (m : ℝ) ≠ 0 := hmpos.ne'
    push_cast
    field_simp [hm0]
  have habs : ‖term31 m‖ = (1 - 1 / (m : ℝ)) ^ (m ^ 2) := by
    unfold term31
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hneg : |(-1 : ℝ)| = 1 := by norm_num
    rw [hneg, one_pow, one_mul, abs_of_nonneg (pow_nonneg hbase0 _)]
  rw [habs, ← hexp_eq]
  exact hpow

private lemma absSeries31_proof : absSeries31 := by
  have hgexp : Summable (fun n : ℕ => Real.exp (-((n + 1 : ℕ) : ℝ))) :=
    (summable_nat_add_iff (f := fun n : ℕ => Real.exp (-(n : ℝ))) 1).mpr
      Real.summable_exp_neg_nat
  have hbound : ∀ᶠ n in atTop, ‖|term31 (n + 1)|‖ ≤ Real.exp (-((n + 1 : ℕ) : ℝ)) := by
    filter_upwards with n
    simpa [Real.norm_eq_abs] using term31_bound (n + 1) (by omega)
  exact Summable.of_norm_bounded_eventually_nat hgexp hbound

private lemma term32_odd_subseq :
    (fun k : ℕ => term32 (2 * k + 1)) =
      fun k : ℕ => -Real.exp (-(1 / (2 * (k : ℝ) + 1))) := by
  funext k
  unfold term32
  have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hodd]
  push_cast
  ring_nf

private lemma tendsto_exp_odd :
    Tendsto (fun k : ℕ => Real.exp (-(1 / (2 * (k : ℝ) + 1)))) atTop (𝓝 1) := by
  have hk : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun k : ℕ => (2 : ℝ) * (k : ℝ)) atTop atTop :=
    hk.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hden : Tendsto (fun k : ℕ => 2 * (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) hmul
  have hinv : Tendsto (fun k : ℕ => (2 * (k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hneg : Tendsto (fun k : ℕ => -(2 * (k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.neg
  have hexp : Tendsto (fun k : ℕ => Real.exp (-(2 * (k : ℝ) + 1)⁻¹)) atTop
      (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hneg
  simpa [Real.exp_zero, one_div] using hexp

private lemma not_series32_proof : ¬ series32 := by
  intro hs
  have hterm : Tendsto (fun n : ℕ => term32 (n + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_terms_zero_of_conditional hs
  have hseq : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ => k) (g := fun k : ℕ => 2 * k)
      (fun k => by omega) tendsto_id
  have hcomp0 : Tendsto (fun k : ℕ => term32 (2 * k + 1)) atTop (𝓝 (0 : ℝ)) :=
    hterm.comp hseq
  have hcomp1 : Tendsto (fun k : ℕ => term32 (2 * k + 1)) atTop (𝓝 (-1)) := by
    rw [term32_odd_subseq]
    simpa using tendsto_exp_odd.neg
  have h01 : (0 : ℝ) = -1 := tendsto_nhds_unique hcomp0 hcomp1
  norm_num at h01

private noncomputable def u33 (n : ℕ) : ℝ :=
  1 / Real.sqrt ((n : ℝ) ^ 2 + 2019 * (n : ℝ) + 1)

private lemma u33_nonneg (n : ℕ) : 0 ≤ u33 n := by
  unfold u33
  positivity

private lemma u33_pos (n : ℕ) : 0 < u33 n := by
  unfold u33
  positivity

private lemma term33_eq_alt (n : ℕ) :
    term33 n = - ((-1 : ℝ) ^ n * u33 n) := by
  unfold term33 u33
  have hodd : (-1 : ℝ) ^ (n + 2019) = -((-1 : ℝ) ^ n) := by
    rw [pow_add]
    have h2019 : (-1 : ℝ) ^ 2019 = -1 := by
      rw [show 2019 = 2 * 1009 + 1 by norm_num, pow_succ, pow_mul]
      norm_num
    rw [h2019]
    ring
  have hden : (((n + 2019 : ℕ) : ℝ) ^ 2 - (2019 : ℝ) * ((n + 2019 : ℕ) : ℝ) + 1) =
      (n : ℝ) ^ 2 + 2019 * (n : ℝ) + 1 := by
    push_cast
    ring
  rw [hodd, hden]
  ring

private lemma abs_term33_eq (n : ℕ) : |term33 n| = u33 n := by
  rw [term33_eq_alt]
  rw [abs_neg, abs_mul, abs_pow]
  have hneg : |(-1 : ℝ)| = 1 := by norm_num
  rw [hneg, one_pow, one_mul, abs_of_nonneg (u33_nonneg n)]

private lemma u33_antitone : Antitone u33 := by
  intro a b hab
  unfold u33
  have hq : (a : ℝ) ^ 2 + 2019 * (a : ℝ) + 1 ≤
      (b : ℝ) ^ 2 + 2019 * (b : ℝ) + 1 := by
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    nlinarith [mul_nonneg (sub_nonneg.mpr hab') (by positivity :
      (0 : ℝ) ≤ (b : ℝ) + (a : ℝ) + 2019)]
  have hpos : 0 < Real.sqrt ((a : ℝ) ^ 2 + 2019 * (a : ℝ) + 1) :=
    Real.sqrt_pos.mpr (by positivity)
  have hle : Real.sqrt ((a : ℝ) ^ 2 + 2019 * (a : ℝ) + 1) ≤
      Real.sqrt ((b : ℝ) ^ 2 + 2019 * (b : ℝ) + 1) :=
    Real.sqrt_le_sqrt hq
  exact one_div_le_one_div_of_le hpos hle

private lemma u33_tendsto_zero : Tendsto u33 atTop (𝓝 (0 : ℝ)) := by
  have hle : ∀ n : ℕ, u33 n ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    unfold u33
    have hpos : 0 < ((n : ℝ) + 1) := by positivity
    have hqle : ((n : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 2 + 2019 * (n : ℝ) + 1 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      nlinarith
    have hsqrt_le : (n : ℝ) + 1 ≤ Real.sqrt ((n : ℝ) ^ 2 + 2019 * (n : ℝ) + 1) := by
      calc
        (n : ℝ) + 1 = Real.sqrt (((n : ℝ) + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((n : ℝ) ^ 2 + 2019 * (n : ℝ) + 1) := Real.sqrt_le_sqrt hqle
    exact one_div_le_one_div_of_le hpos hsqrt_le
  have h0 : ∀ n : ℕ, 0 ≤ u33 n := u33_nonneg
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact squeeze_zero h0 hle hinv

private lemma series33_proof : series33 := by
  obtain ⟨l, hl⟩ := u33_antitone.tendsto_alternating_series_of_tendsto_zero
    u33_tendsto_zero
  have hfun : (fun n : ℕ => ∑ i ∈ Finset.range n, term33 i) =
      fun n : ℕ => -(∑ i ∈ Finset.range n, ((-1 : ℝ) ^ i * u33 i)) := by
    funext n
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact term33_eq_alt i
  have hpartial : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, term33 i)
      atTop (𝓝 (-l)) := by
    rw [hfun]
    simpa using hl.neg
  exact summable_conditional_of_partial hpartial

private lemma not_absSeries33_proof : ¬ absSeries33 := by
  intro hs
  unfold absSeries33 at hs
  have hu_summable : Summable u33 := by
    simpa [abs_term33_eq] using hs
  have hg_nonneg : ∀ n : ℕ, 0 ≤ (1 : ℝ) / ((n + 2019 : ℕ) : ℝ) := by
    intro n
    positivity
  have hg_le : ∀ n : ℕ, (1 : ℝ) / ((n + 2019 : ℕ) : ℝ) ≤ u33 n := by
    intro n
    unfold u33
    have hpos : 0 < ((n + 2019 : ℕ) : ℝ) := by positivity
    have hq : (n : ℝ) ^ 2 + 2019 * (n : ℝ) + 1 ≤ ((n + 2019 : ℕ) : ℝ) ^ 2 := by
      push_cast
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      nlinarith
    have hsqrt_le : Real.sqrt ((n : ℝ) ^ 2 + 2019 * (n : ℝ) + 1) ≤
        ((n + 2019 : ℕ) : ℝ) := by
      calc
        Real.sqrt ((n : ℝ) ^ 2 + 2019 * (n : ℝ) + 1)
            ≤ Real.sqrt (((n + 2019 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hq
        _ = ((n + 2019 : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
    have hsqpos : 0 < Real.sqrt ((n : ℝ) ^ 2 + 2019 * (n : ℝ) + 1) :=
      Real.sqrt_pos.mpr (by positivity)
    exact one_div_le_one_div_of_le hsqpos hsqrt_le
  have hg_summable : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2019 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le hg_nonneg hg_le hu_summable
  have hharm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 2019).mp hg_summable
  exact Real.not_summable_one_div_natCast hharm

theorem p3_1 : p3_1_stmt := absSeries31_proof

theorem p3_2 : p3_2_stmt := not_series32_proof

theorem p3_3 : p3_3_stmt := ⟨series33_proof, not_absSeries33_proof⟩

end

end awesome_exams.ma127.midterm.y2019_spring.p3
