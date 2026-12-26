module

public import awesome_exams.ma127.midterm.y2018_spring_2.p2.statement
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p2

open Filter
open scoped Topology

@[expose] public section

private lemma summable_conditional_of_tendsto {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l)) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine ⟨l, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simpa [Function.comp_def] using h

private lemma tendsto_partial_of_summable_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := hf
  refine ⟨l, ?_⟩
  unfold HasSum at hl
  rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hl
  simpa [Function.comp_def] using hl

private lemma tendsto_terms_zero_of_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    Tendsto f atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨l, hl⟩ := tendsto_partial_of_summable_conditional hf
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

private lemma abs_term2 (x : ℝ) (n : ℕ) :
    |term2 x n| = |x| ^ (n + 1) / Real.sqrt (((n : ℝ) + 1) ^ 2 + 3) := by
  unfold term2
  rw [abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_pos (Real.sqrt_pos.mpr (by positivity))]

private lemma den2_pos (n : ℕ) :
    0 < Real.sqrt (((n : ℝ) + 1) ^ 2 + 3) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma den2_ge_one (n : ℕ) :
    (1 : ℝ) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2 + 3) := by
  have h : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 + 3 := by
    have hsq : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := sq_nonneg _
    linarith
  have := Real.sqrt_le_sqrt h
  simpa using this

private lemma den2_le (n : ℕ) :
    Real.sqrt (((n : ℝ) + 1) ^ 2 + 3) ≤ 2 * ((n : ℝ) + 1) := by
  have hm1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hm2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hm1 2
  have hsq : ((n : ℝ) + 1) ^ 2 + 3 ≤ (2 * ((n : ℝ) + 1)) ^ 2 := by
    nlinarith [hm2]
  calc
    Real.sqrt (((n : ℝ) + 1) ^ 2 + 3) ≤
        Real.sqrt ((2 * ((n : ℝ) + 1)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * ((n : ℝ) + 1) := Real.sqrt_sq (by positivity)

private lemma absSeries2_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : absSeries2 x := by
  unfold absSeries2
  have hgeom : Summable (fun n : ℕ => |x| ^ n) :=
    summable_geometric_of_abs_lt_one (by simpa using hx)
  have hgeom' : Summable (fun n : ℕ => |x| ^ (n + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => |x| ^ n) 1).mpr hgeom
  have hle : ∀ n : ℕ, |term2 x n| ≤ |x| ^ (n + 1) := by
    intro n
    rw [abs_term2]
    exact div_le_self (pow_nonneg (abs_nonneg x) _) (den2_ge_one n)
  exact hgeom'.of_nonneg_of_le (fun n => abs_nonneg _) hle

private lemma not_absSeries2_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : ¬ absSeries2 x := by
  intro h
  obtain ⟨a, ha⟩ := h
  have hle : ∀ n : ℕ,
      (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) ≤ |term2 x n| := by
    intro n
    rw [abs_term2]
    have hm_pos : 0 < (n : ℝ) + 1 := by positivity
    have hnum : (1 : ℝ) ≤ |x| ^ (n + 1) := one_le_pow₀ hx
    have hden_pos := den2_pos n
    have hden_le := den2_le n
    calc
      (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) = 1 / (2 * ((n : ℝ) + 1)) := by
        field_simp
      _ ≤ 1 / Real.sqrt (((n : ℝ) + 1) ^ 2 + 3) := by
        exact one_div_le_one_div_of_le hden_pos (by linarith [hden_le])
      _ ≤ |x| ^ (n + 1) / Real.sqrt (((n : ℝ) + 1) ^ 2 + 3) :=
        div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
  have hH : Tendsto (fun n : ℕ =>
      ∑ i ∈ Finset.range n, (1 / 2 : ℝ) * (1 / ((i : ℝ) + 1))) atTop atTop := by
    have h0 := Real.tendsto_sum_range_one_div_nat_succ_atTop
    have h1 := h0.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    simpa [Finset.mul_sum] using h1
  have hle_sum : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, (1 / 2 : ℝ) * (1 / ((i : ℝ) + 1)) ≤
        ∑ i ∈ Finset.range n, |term2 x i| := by
    intro n
    exact Finset.sum_le_sum (fun i _ => hle i)
  have hS_atTop : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, |term2 x i|)
      atTop atTop := tendsto_atTop_mono hle_sum hH
  exact (not_tendsto_nhds_of_tendsto_atTop hS_atTop a) ha.tendsto_sum_nat

private lemma absSeries2_iff (x : ℝ) : absSeries2 x ↔ -1 < x ∧ x < 1 := by
  constructor
  · intro h
    by_contra hnot
    rw [not_and_or] at hnot
    rcases hnot with hle | hge
    · have hxle : x ≤ -1 := le_of_not_gt hle
      have hx1 : (1 : ℝ) ≤ |x| := by
        rw [abs_of_neg (by linarith)]
        linarith
      exact not_absSeries2_of_one_le_abs hx1 h
    · have hxge : 1 ≤ x := le_of_not_gt hge
      have hx1 : (1 : ℝ) ≤ |x| := by
        rw [abs_of_pos (by linarith)]
        linarith
      exact not_absSeries2_of_one_le_abs hx1 h
  · rintro ⟨h1, h2⟩
    exact absSeries2_of_abs_lt_one (abs_lt.mpr ⟨h1, h2⟩)

private lemma series2_of_absSeries2 {x : ℝ} (h : absSeries2 x) : series2 x := by
  unfold absSeries2 at h
  unfold series2
  have hnorm : Summable (fun n : ℕ => ‖term2 x n‖) := by
    simpa [Real.norm_eq_abs] using h
  have huncond : Summable (fun n : ℕ => term2 x n) := hnorm.of_norm
  refine Summable.mono_filter (f := fun n : ℕ => term2 x n)
    (L₁ := SummationFilter.conditional ℕ)
    (L₂ := SummationFilter.unconditional ℕ) huncond ?_
  simpa using (SummationFilter.le_atTop : (SummationFilter.conditional ℕ).filter ≤ atTop)

private noncomputable def f2one (n : ℕ) : ℝ :=
  1 / Real.sqrt (((n : ℝ) + 1) ^ 2 + 3)

private lemma f2one_antitone : Antitone f2one := by
  intro a b hab
  unfold f2one
  have hac : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hab 1
  have hpow : ((a : ℝ) + 1) ^ 2 ≤ ((b : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hac 2
  have hsq : ((a : ℝ) + 1) ^ 2 + 3 ≤ ((b : ℝ) + 1) ^ 2 + 3 := by linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  exact one_div_le_one_div_of_le (den2_pos a) hsqrt

private lemma f2one_tendsto_zero : Tendsto f2one atTop (𝓝 (0 : ℝ)) := by
  have hden_atTop : Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) + 1) ^ 2 + 3))
      atTop atTop := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop (R := ℝ))
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) + 1) (fun n => ?_) hnat
    have h : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 + 3 := by linarith
    calc
      (n : ℝ) + 1 = Real.sqrt (((n : ℝ) + 1) ^ 2) := by
        rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt (((n : ℝ) + 1) ^ 2 + 3) := Real.sqrt_le_sqrt h
  have hinv := hden_atTop.inv_tendsto_atTop
  refine hinv.congr' (Eventually.of_forall fun n => ?_)
  simp [f2one, one_div]

private lemma series2_one : series2 1 := by
  unfold series2
  obtain ⟨l, hl⟩ := Antitone.tendsto_alternating_series_of_tendsto_zero
    f2one_antitone f2one_tendsto_zero
  have hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, term2 1 i) atTop (𝓝 (-l)) := by
    have h := hl.neg
    have hfun : (fun n : ℕ => ∑ i ∈ Finset.range n, term2 1 i) =
        fun n : ℕ => -(∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * f2one i) := by
      funext n
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [term2, f2one, one_pow, mul_one]
      rw [pow_succ, div_eq_mul_inv, one_div]
      ring
    rw [hfun]
    exact h
  exact summable_conditional_of_tendsto hsum

private lemma term2_neg_one_eq (n : ℕ) :
    term2 (-1) n = 1 / Real.sqrt (((n : ℝ) + 1) ^ 2 + 3) := by
  unfold term2
  have hprod : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
    rw [← pow_two, ← pow_mul]
    rw [show (n + 1) * 2 = 2 * (n + 1) by ring, pow_mul]
    norm_num
  rw [hprod]

private lemma not_series2_neg_one : ¬ series2 (-1) := by
  intro hs
  unfold series2 at hs
  obtain ⟨l, hl⟩ := tendsto_partial_of_summable_conditional hs
  have hH : Tendsto (fun n : ℕ =>
      ∑ i ∈ Finset.range n, (1 / 2 : ℝ) * (1 / ((i : ℝ) + 1))) atTop atTop := by
    have h0 := Real.tendsto_sum_range_one_div_nat_succ_atTop
    have h1 := h0.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    simpa [Finset.mul_sum] using h1
  have hle : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, (1 / 2 : ℝ) * (1 / ((i : ℝ) + 1)) ≤
        ∑ i ∈ Finset.range n, term2 (-1) i := by
    intro n
    apply Finset.sum_le_sum
    intro i _
    rw [term2_neg_one_eq]
    have hm_pos : 0 < (i : ℝ) + 1 := by positivity
    have hden_pos := den2_pos i
    have hden_le := den2_le i
    calc
      (1 / 2 : ℝ) * (1 / ((i : ℝ) + 1)) = 1 / (2 * ((i : ℝ) + 1)) := by
        field_simp
      _ ≤ 1 / Real.sqrt (((i : ℝ) + 1) ^ 2 + 3) := by
        exact one_div_le_one_div_of_le hden_pos (by linarith [hden_le])
  have hS_atTop : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, term2 (-1) i)
      atTop atTop := tendsto_atTop_mono hle hH
  exact (not_tendsto_nhds_of_tendsto_atTop hS_atTop l) hl

private lemma eventually_one_le_abs_term2 {x : ℝ} (hx : 1 < |x|) :
    ∀ᶠ n in atTop, (1 : ℝ) ≤ |term2 x n| := by
  have hlo := isLittleO_coe_const_pow_of_one_lt (R := ℝ) hx
  have hev := hlo.bound (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hn' : (n : ℝ) ≤ (1 / 4 : ℝ) * |x| ^ n := by
    have hn_cast : ‖(n : ℝ)‖ = (n : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
    have hn_pow : ‖|x| ^ n‖ = |x| ^ n := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) n)]
    simpa [hn_cast, hn_pow] using hn
  have hfour : (4 : ℝ) * (n : ℝ) ≤ |x| ^ n := by nlinarith [hn']
  have hbig : 2 * ((n : ℝ) + 1) ≤ |x| ^ (n + 1) := by
    have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hc1 : (1 : ℝ) ≤ |x| := le_of_lt hx
    have hpow_nonneg : 0 ≤ |x| ^ n := pow_nonneg (abs_nonneg x) n
    have hcpow : |x| ^ n ≤ |x| * |x| ^ n := by
      simpa using mul_le_mul_of_nonneg_right hc1 hpow_nonneg
    have h4n : 2 * ((n : ℝ) + 1) ≤ 4 * (n : ℝ) := by nlinarith
    rw [pow_succ']
    nlinarith
  have hpoint : (1 : ℝ) ≤ |term2 x n| := by
    rw [abs_term2]
    have hnum_nonneg : 0 ≤ |x| ^ (n + 1) := pow_nonneg (abs_nonneg x) _
    have hden_pos := den2_pos n
    have hden_le := den2_le n
    have hm_pos : 0 < 2 * ((n : ℝ) + 1) := by positivity
    have hratio : (1 : ℝ) ≤ |x| ^ (n + 1) / (2 * ((n : ℝ) + 1)) := by
      rw [one_le_div hm_pos]
      exact hbig
    have hstep : |x| ^ (n + 1) / (2 * ((n : ℝ) + 1)) ≤
        |x| ^ (n + 1) / Real.sqrt (((n : ℝ) + 1) ^ 2 + 3) :=
      div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
    exact hratio.trans hstep
  exact hpoint

private lemma not_series2_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : ¬ series2 x := by
  intro hs
  unfold series2 at hs
  have hterm0 := tendsto_terms_zero_of_conditional hs
  have hnorm0 : Tendsto (fun n : ℕ => |term2 x n|) atTop (𝓝 0) := by
    have h := hterm0.norm
    simpa [Real.norm_eq_abs] using h
  have hev := eventually_one_le_abs_term2 hx
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm0 hev
  norm_num at h10

theorem p2_1 : p2_1_stmt := by
  unfold p2_1_stmt
  intro x
  constructor
  · intro h
    by_contra hnot
    rw [not_and_or] at hnot
    rcases hnot with hle | hgt
    · have hxle : x ≤ -1 := le_of_not_gt hle
      rcases lt_or_eq_of_le hxle with hlt | rfl
      · have habs : (1 : ℝ) < |x| := by
          rw [abs_of_neg (by linarith)]
          linarith
        exact not_series2_of_one_lt_abs habs h
      · exact not_series2_neg_one h
    · have hxgt : 1 < x := lt_of_not_ge hgt
      have habs : (1 : ℝ) < |x| := by
        rw [abs_of_pos (by linarith)]
        linarith
      exact not_series2_of_one_lt_abs habs h
  · rintro ⟨h1, h2⟩
    by_cases hlt : x < 1
    · exact series2_of_absSeries2 (absSeries2_of_abs_lt_one (abs_lt.mpr ⟨h1, hlt⟩))
    · have hx1 : x = 1 := le_antisymm h2 (le_of_not_gt hlt)
      subst hx1
      exact series2_one

theorem p2_2 : p2_2_stmt := by
  unfold p2_2_stmt
  constructor
  · intro x
    exact absSeries2_iff x
  · intro x
    constructor
    · rintro ⟨hs, hnotabs⟩
      have hp : -1 < x ∧ x ≤ 1 := (p2_1 x).mp hs
      by_contra hne
      have hlt : x < 1 := lt_of_le_of_ne hp.2 hne
      exact hnotabs ((absSeries2_iff x).mpr ⟨hp.1, hlt⟩)
    · intro hx
      subst hx
      refine ⟨series2_one, ?_⟩
      exact not_absSeries2_of_one_le_abs (by norm_num)

theorem p2 : p2_stmt := ⟨p2_1, p2_2⟩

end

end awesome_exams.ma127.midterm.y2018_spring_2.p2
