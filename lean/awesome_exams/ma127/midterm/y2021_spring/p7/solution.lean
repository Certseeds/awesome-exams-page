module

public import awesome_exams.ma127.midterm.y2021_spring.p7.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.CategoryTheory.Category.Init
import Mathlib.MeasureTheory.OuterMeasure.Defs -- shake: keep
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p7

@[expose] public section

open Filter MeasureTheory
open scoped Topology

private lemma summable_conditional_iff (f : ℕ → ℝ) :
    Summable f (SummationFilter.conditional ℕ) ↔
      ∃ a, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 a) := by
  rw [Summable]
  simp only [HasSum, SummationFilter.conditional_filter_eq_map_range]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [Filter.tendsto_map'_iff] at ha
    simpa [Function.comp_def] using ha
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [Filter.tendsto_map'_iff]
    simpa [Function.comp_def] using ha

private lemma conditional_summable_tendsto_zero {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := (summable_conditional_iff f).mp hf
  have hS1 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 a) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr ha
  have hdiff : Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range (n + 1), f i) - (∑ i ∈ Finset.range n, f i))
      atTop (𝓝 (a - a)) := hS1.sub ha
  have hzero : (fun n : ℕ =>
      (∑ i ∈ Finset.range (n + 1), f i) - (∑ i ∈ Finset.range n, f i)) = f := by
    funext n
    rw [Finset.sum_range_succ]
    ring
  rw [hzero, sub_self] at hdiff
  exact hdiff

private lemma coeff_ge_inv (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) / (n : ℝ) ≤ ((n : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_div_iff₀ hnpos (by positivity : 0 < (n : ℝ) * ((n : ℝ) + 1))]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma coeff_le_two (n : ℕ) :
    ((n : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 1)) ≤ 2 := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) * ((n : ℝ) + 1))]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    nlinarith

private lemma term7_ge_inv {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    (1 : ℝ) / ((k : ℝ) + 1) ≤ term7 x (k + 1) := by
  have hcoeff := coeff_ge_inv (k + 1) (by omega)
  have hcoeff' : (1 : ℝ) / ((k : ℝ) + 1) ≤
      (((k + 1 : ℕ) : ℝ) + 2) / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by
    simpa [Nat.cast_add, Nat.cast_one] using hcoeff
  have hpow : (1 : ℝ) ≤ x ^ (k + 1) := one_le_pow₀ hx
  have hcoeff_nonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) + 2 /
      (1 : ℝ) := by positivity
  have hcoeff_nonneg' : 0 ≤ (((k + 1 : ℕ) : ℝ) + 2) /
      (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by positivity
  calc (1 : ℝ) / ((k : ℝ) + 1)
      = ((1 : ℝ) / ((k : ℝ) + 1)) * 1 := by ring
    _ ≤ ((((k + 1 : ℕ) : ℝ) + 2) /
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) * x ^ (k + 1) := by
        gcongr
    _ = term7 x (k + 1) := by
        simp [term7]

private lemma h_antitone : Antitone (fun m : ℕ =>
    ((m : ℝ) + 3) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
  apply antitone_nat_of_succ_le
  intro m
  push_cast
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1 + 2))
    (by positivity : (0 : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 2))]
  nlinarith [show (0 : ℝ) ≤ (m : ℝ) by exact Nat.cast_nonneg m]

private lemma h_tendsto_zero :
    Tendsto (fun m : ℕ => ((m : ℝ) + 3) / (((m : ℝ) + 1) * ((m : ℝ) + 2)))
      atTop (𝓝 0) := by
  have hden : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun m : ℕ => (3 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop hden 3
  refine squeeze_zero (fun m => ?_) (fun m => ?_) hg
  · positivity
  · rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 2))
      (by positivity : (0 : ℝ) < ((m : ℝ) + 1))]
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) by exact Nat.cast_nonneg m]

private lemma rpow_div_tendsto_atTop {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => r ^ n / (n : ℝ)) atTop atTop := by
  have hnd : Tendsto (fun n : ℕ => (n : ℝ) / r ^ n) atTop (𝓝 0) := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
    simpa using h
  have hrpos : Tendsto (fun n : ℕ => (n : ℝ) / r ^ n) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact hnd
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_pos (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ))
        (pow_pos (by linarith) n)
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) / r ^ n)⁻¹) atTop atTop :=
    hrpos.inv_tendsto_nhdsGT_zero
  have hfun : (fun n : ℕ => ((n : ℝ) / r ^ n)⁻¹) = fun n : ℕ => r ^ n / (n : ℝ) := by
    funext n
    rw [inv_div]
  rwa [hfun] at hinv

private lemma term7_abs_le_two (x : ℝ) (n : ℕ) :
    |term7 x n| ≤ 2 * |x| ^ n := by
  have hcoeff := coeff_le_two n
  have hcoeff_nonneg : 0 ≤ ((n : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 1)) := by
    by_cases hn : n = 0
    · subst n; simp
    · positivity
  have hterm : term7 x n = (((n : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 1))) * x ^ n := rfl
  rw [hterm, abs_mul, abs_pow, abs_of_nonneg hcoeff_nonneg]
  exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (abs_nonneg x) n)

theorem p7_1 : p7_1_stmt := by
  intro x
  constructor
  · intro hsum
    have hterm0 : Tendsto (fun n : ℕ => term7 x n) atTop (𝓝 0) :=
      conditional_summable_tendsto_zero hsum
    constructor
    · by_contra hle
      have hxlt : x < -1 := not_le.mp hle
      have hr : 1 < -x := by linarith
      have htop := rpow_div_tendsto_atTop hr
      have htop' : Tendsto (fun n : ℕ => |x| ^ n / (n : ℝ)) atTop atTop := by
        simpa [abs_of_neg (by linarith : x < 0)] using htop
      have hev : ∀ᶠ n : ℕ in atTop, |x| ^ n / (n : ℝ) ≤ |term7 x n| := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hcoeff := coeff_ge_inv n hn
        have hxabs_nonneg : 0 ≤ |x| ^ n := pow_nonneg (abs_nonneg x) n
        have hcoeff_nonneg : 0 ≤ ((n : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 1)) := by positivity
        have hterm : term7 x n = (((n : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 1))) * x ^ n := rfl
        rw [hterm, abs_mul, abs_pow, abs_of_nonneg hcoeff_nonneg]
        calc |x| ^ n / (n : ℝ) = (1 : ℝ) / (n : ℝ) * |x| ^ n := by ring
          _ ≤ (((n : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 1))) * |x| ^ n := by
              exact mul_le_mul_of_nonneg_right hcoeff hxabs_nonneg
      have htop2 : Tendsto (fun n : ℕ => |term7 x n|) atTop atTop :=
        Filter.tendsto_atTop_mono' atTop hev htop'
      have h0abs : Tendsto (fun n : ℕ => |term7 x n|) atTop (𝓝 0) := by
        have := hterm0.abs
        simpa using this
      exact not_tendsto_nhds_of_tendsto_atTop htop2 (0 : ℝ) h0abs
    · by_contra hge
      have hxge : 1 ≤ x := not_lt.mp hge
      let H : ℕ → ℝ := fun N => ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)
      let S : ℕ → ℝ := fun N => ∑ i ∈ Finset.range N, term7 x i
      have hH : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
      have hle : ∀ N : ℕ, H N ≤ S (N + 1) := by
        intro N
        dsimp [H, S]
        calc (∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1))
            ≤ ∑ i ∈ Finset.range N, term7 x (i + 1) :=
              Finset.sum_le_sum (fun i _ => term7_ge_inv hxge i)
          _ = ∑ i ∈ Finset.range (N + 1), term7 x i := by
              rw [Finset.sum_range_succ']
              simp [term7]
      have hStop : Tendsto (fun N : ℕ => S (N + 1)) atTop atTop :=
        Filter.tendsto_atTop_mono hle hH
      have hSt : Tendsto S atTop atTop := (Filter.tendsto_add_atTop_iff_nat 1).mp hStop
      obtain ⟨a, ha⟩ := (summable_conditional_iff _).mp hsum
      exact not_tendsto_nhds_of_tendsto_atTop hSt a ha
  · rintro ⟨hxlow, hxhigh⟩
    rcases eq_or_lt_of_le hxlow with hx_eq | hx_gt
    · -- x = -1
      rw [← hx_eq]
      let h : ℕ → ℝ := fun m => ((m : ℝ) + 3) / (((m : ℝ) + 1) * ((m : ℝ) + 2))
      have hanti : Antitone h := h_antitone
      have ht0 : Tendsto h atTop (𝓝 0) := h_tendsto_zero
      have hterm_eq : ∀ n : ℕ, term7 (-1 : ℝ) (n + 1) = - ((-1 : ℝ) ^ n * h n) := by
        intro n
        simp only [term7, h]
        push_cast
        rw [pow_succ']
        ring
      have hST : ∀ M : ℕ, (∑ n ∈ Finset.range (M + 1), term7 (-1 : ℝ) n) =
          - (∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * h n) := by
        intro M
        induction M with
        | zero =>
            simp [term7]
        | succ m ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hterm_eq m]
            ring
      obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero ht0
      have hSshift : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), term7 (-1 : ℝ) n)
          atTop (𝓝 (-l)) := by
        refine hl.neg.congr' ?_
        filter_upwards with M
        exact (hST M).symm
      have hS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, term7 (-1 : ℝ) n)
          atTop (𝓝 (-l)) := (Filter.tendsto_add_atTop_iff_nat 1).mp hSshift
      exact (summable_conditional_iff _).mpr ⟨-l, hS⟩
    · -- -1 < x < 1
      have habs : |x| < 1 := abs_lt.mpr ⟨hx_gt, hxhigh⟩
      have hgeo : Summable (fun n : ℕ => (2 : ℝ) * |x| ^ n) :=
        (summable_geometric_of_lt_one (abs_nonneg x) habs).mul_left 2
      have hnorm : Summable (fun n : ℕ => ‖term7 x n‖) := by
        refine Summable.of_norm_bounded hgeo (fun n => ?_)
        simpa [Real.norm_eq_abs, abs_abs] using term7_abs_le_two x n
      have huncond : Summable (fun n : ℕ => term7 x n) := Summable.of_norm hnorm
      have hle_filter : (SummationFilter.conditional ℕ).filter ≤
          (SummationFilter.unconditional ℕ).filter :=
        SummationFilter.LeAtTop.le_atTop
      exact huncond.mono_filter hle_filter

private lemma term7_pointwise_shift (x : ℝ) (n : ℕ) :
    term7 x (n + 1) =
      2 * (x ^ (n + 1) / ((n : ℝ) + 1)) - x ^ (n + 1) / ((n : ℝ) + 2) := by
  simp only [term7]
  push_cast
  field_simp
  ring

theorem p7_2 : p7_2_stmt := by
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    have hzero : (fun n : ℕ => term7 0 n) = fun _ => (0 : ℝ) := by
      funext n
      by_cases hn : n = 0
      · subst n
        simp [term7]
      · simp [term7, zero_pow hn]
    rw [hzero, f7sum]
    simp [hasSum_zero]
  · have hxne : x ≠ 0 := hx0
    let A : ℕ → ℝ := fun n => x ^ (n + 1) / ((n : ℝ) + 1)
    let B : ℕ → ℝ := fun n => x ^ n / ((n : ℝ) + 1)
    have hA : HasSum A (-Real.log (1 - x)) := by
      simpa [A] using Real.hasSum_pow_div_log_of_abs_lt_one hx
    have hB : HasSum B (x⁻¹ * (-Real.log (1 - x))) := by
      have h := hA.mul_left x⁻¹
      have hfun : (fun n : ℕ => x⁻¹ * A n) = B := by
        funext n
        simp only [A, B]
        rw [pow_succ']
        field_simp [hxne]
      rwa [hfun] at h
    have hBshift : HasSum (fun n : ℕ => B (n + 1)) (x⁻¹ * (-Real.log (1 - x)) - 1) := by
      have h := (hasSum_nat_add_iff' 1 (f := B) (g := x⁻¹ * (-Real.log (1 - x)))).mpr hB
      simpa [B] using h
    let S : ℝ := 2 * (-Real.log (1 - x)) - (x⁻¹ * (-Real.log (1 - x)) - 1)
    have hcomb : HasSum (fun n : ℕ => 2 * A n - B (n + 1)) S := by
      dsimp [S]
      exact (hA.mul_left 2).sub hBshift
    have hshift : HasSum (fun n : ℕ => term7 x (n + 1)) S := by
      have hfun : (fun n : ℕ => term7 x (n + 1)) = fun n : ℕ => 2 * A n - B (n + 1) := by
        funext n
        rw [term7_pointwise_shift]
        simp only [A, B]
        push_cast
        ring
      rw [hfun]
      exact hcomb
    have h0 : term7 x 0 = 0 := by
      simp [term7]
    have hS : S = f7sum x := by
      have hf : f7sum x = 1 + Real.log (1 - x) * (1 / x - 2) := by
        simp [f7sum, hx0]
      rw [hf]
      simp only [S, one_div]
      ring
    have hleft : HasSum (fun n : ℕ => term7 x (n + 1))
        (S - ∑ i ∈ Finset.range 1, term7 x i) := by
      simpa [h0] using hshift
    have hfinal := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => term7 x n) (g := S)).mp hleft
    rwa [hS] at hfinal

end

end awesome_exams.ma127.midterm.y2021_spring.p7
