module

public import awesome_exams.ma127.final.y2024_spring.p6.statement

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p6

open Filter
open scoped Topology BigOperators

public section

private lemma convergesAt6_iff_tendsto {a : ℕ → ℝ} {x : ℝ} :
    convergesAt6 a x ↔
      ∃ A : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
        a i * (x - 1) ^ (i + 1)) atTop (𝓝 A) := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hA
    exact hA
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    exact hA

private lemma tendsto_terms_zero_of_converges {a : ℕ → ℝ} {x : ℝ}
    (h : convergesAt6 a x) :
    Tendsto (fun n : ℕ => a n * (x - 1) ^ (n + 1)) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := convergesAt6_iff_tendsto.mp h
  have h1 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1),
      a i * (x - 1) ^ (i + 1)) atTop (𝓝 A) :=
    hA.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (n + 1),
      a i * (x - 1) ^ (i + 1)) - (∑ i ∈ Finset.range n,
        a i * (x - 1) ^ (i + 1))) atTop (𝓝 (A - A)) := h1.sub hA
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards with n
  rw [Finset.sum_range_succ]
  ring

private lemma summable_unconditional_to_conditional {f : ℕ → ℝ} (hf : Summable f) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine Summable.mono_filter (L₁ := SummationFilter.conditional ℕ)
    (L₂ := SummationFilter.unconditional ℕ) hf ?_
  simpa using (SummationFilter.le_atTop : (SummationFilter.conditional ℕ).filter ≤ atTop)

private lemma nonneg_of_decreasing_limit_zero {a : ℕ → ℝ}
    (hdec : IsDecreasing6 a) (hlim : HasLimitZero6 a) :
    ∀ n : ℕ, 0 ≤ a n := by
  intro n
  have hanti := antitone_nat_of_succ_le hdec
  have hev : ∀ᶠ k in atTop, a k ≤ a n :=
    eventually_atTop.mpr ⟨n, fun k hk => hanti hk⟩
  exact le_of_tendsto hlim hev

private lemma sum_range_pow_succ_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, q ^ (k + 1) ≤ q / (1 - q) := by
  have hqne : q ≠ 1 := hq1.ne
  have hdenpos : 0 < 1 - q := by linarith
  have hpow_nonneg : 0 ≤ q ^ m := pow_nonneg hq0 m
  calc ∑ k ∈ Finset.range m, q ^ (k + 1)
      = q * ∑ k ∈ Finset.range m, q ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_succ']
    _ = q * ((q ^ m - 1) / (q - 1)) := by rw [geom_sum_eq hqne m]
    _ = q * ((1 - q ^ m) / (1 - q)) := by
        have hqsub : q - 1 ≠ 0 := by linarith
        field_simp [hqne, hdenpos.ne', hqsub]
        ring
    _ ≤ q * (1 / (1 - q)) := by
        gcongr
        linarith
    _ = q / (1 - q) := by ring

private lemma convergesAt6_of_pos_lt_two {a : ℕ → ℝ}
    (hdec : IsDecreasing6 a) (hlim : HasLimitZero6 a) {x : ℝ}
    (hx0 : 0 < x) (hx2 : x < 2) : convergesAt6 a x := by
  have hnonneg := nonneg_of_decreasing_limit_zero hdec hlim
  have hanti := antitone_nat_of_succ_le hdec
  let t : ℝ := x - 1
  have ht1 : -1 < t := by dsimp [t]; linarith
  have ht2 : t < 1 := by dsimp [t]; linarith
  let r : ℝ := |t|
  have hr0 : 0 ≤ r := abs_nonneg t
  have hr1 : r < 1 := by
    dsimp [r]
    exact abs_lt.mpr ⟨ht1, ht2⟩
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hshift : Summable (fun n : ℕ => r ^ (n + 1)) := by
    refine (hgeom.mul_left r).congr ?_
    intro n
    rw [pow_succ']
  have hg : Summable (fun n : ℕ => a 0 * r ^ (n + 1)) := hshift.mul_left (a 0)
  have hbound : ∀ n : ℕ, ‖a n * t ^ (n + 1)‖ ≤ a 0 * r ^ (n + 1) := by
    intro n
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    rw [abs_of_nonneg (hnonneg n)]
    have hanle : a n ≤ a 0 := hanti (Nat.zero_le n)
    exact mul_le_mul_of_nonneg_right hanle (pow_nonneg hr0 (n + 1))
  have huncond : Summable (fun n : ℕ => a n * t ^ (n + 1)) :=
    Summable.of_norm_bounded hg hbound
  have hcond : Summable (fun n : ℕ => a n * t ^ (n + 1))
      (SummationFilter.conditional ℕ) := summable_unconditional_to_conditional huncond
  simpa [convergesAt6, t] using hcond

private lemma convergesAt6_zero {a : ℕ → ℝ}
    (hdec : IsDecreasing6 a) (hlim : HasLimitZero6 a) : convergesAt6 a 0 := by
  have hanti := antitone_nat_of_succ_le hdec
  obtain ⟨l, hl⟩ := Antitone.tendsto_alternating_series_of_tendsto_zero hanti hlim
  have hfun : (fun n : ℕ => ∑ i ∈ Finset.range n,
      a i * ((0 : ℝ) - 1) ^ (i + 1)) =
      fun n => -∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * a i := by
    funext n
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hpow : ((0 : ℝ) - 1) ^ (i + 1) = -((-1 : ℝ) ^ i) := by
      rw [show ((0 : ℝ) - 1) = (-1 : ℝ) by norm_num, pow_succ']
      ring
    rw [hpow]
    ring
  have hlimsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
      a i * ((0 : ℝ) - 1) ^ (i + 1)) atTop (𝓝 (-l)) := by
    rw [hfun]
    exact hl.neg
  exact convergesAt6_iff_tendsto.mpr ⟨-l, hlimsum⟩

private lemma sum_range_monotone_of_nonneg {a : ℕ → ℝ} (hnonneg : ∀ n, 0 ≤ a n) :
    Monotone (fun n : ℕ => ∑ i ∈ Finset.range n, a i) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (hnonneg n)

private lemma not_convergesAt6_at_two {a : ℕ → ℝ}
    (hdec : IsDecreasing6 a) (hlim : HasLimitZero6 a)
    (hpsub : PartialSumsUnbounded6 a) : ¬ convergesAt6 a 2 := by
  intro hconv
  have hnonneg := nonneg_of_decreasing_limit_zero hdec hlim
  have hmono := sum_range_monotone_of_nonneg hnonneg
  obtain ⟨A, hA⟩ := convergesAt6_iff_tendsto.mp hconv
  have hfun : (fun n : ℕ => ∑ i ∈ Finset.range n, a i * ((2 : ℝ) - 1) ^ (i + 1)) =
      fun n : ℕ => ∑ i ∈ Finset.range n, a i := by
    funext n
    apply Finset.sum_congr rfl
    intro i _
    norm_num
  rw [hfun] at hA
  have hltEv : ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, a i) < A + 1 := by
    have hev := (Metric.tendsto_nhds.mp hA) 1 (by norm_num)
    filter_upwards [hev] with n hn
    rw [Real.dist_eq] at hn
    have := (abs_lt.mp hn).2
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp hltEv
  obtain ⟨N0, hN0⟩ := hpsub (A + 1)
  let n : ℕ := max M N0
  have h1 : (∑ i ∈ Finset.range n, a i) < A + 1 := hM n (le_max_left M N0)
  have h2 : (∑ i ∈ Finset.range N0, a i) ≤ ∑ i ∈ Finset.range n, a i :=
    hmono (le_max_right M N0)
  linarith

private lemma diverges_of_abs_gt_one {a : ℕ → ℝ}
    (hdec : IsDecreasing6 a) (hlim : HasLimitZero6 a)
    (hpsub : PartialSumsUnbounded6 a) {t : ℝ} (ht : 1 < |t|) :
    ¬ Summable (fun n : ℕ => a n * t ^ (n + 1)) (SummationFilter.conditional ℕ) := by
  intro hconv
  have hnonneg := nonneg_of_decreasing_limit_zero hdec hlim
  have hmono := sum_range_monotone_of_nonneg hnonneg
  have hterms0 := tendsto_terms_zero_of_converges
    (a := a) (x := t + 1) (by simpa [convergesAt6] using hconv)
  have hterms : Tendsto (fun n : ℕ => a n * t ^ (n + 1)) atTop (𝓝 0) := by
    simpa [add_sub_cancel_right] using hterms0
  let q : ℝ := (|t|)⁻¹
  have hrpos : 0 < |t| := by linarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    dsimp [q]
    exact inv_lt_one_of_one_lt₀ ht
  have hev0 := (Metric.tendsto_nhds.mp hterms) 1 (by norm_num)
  have hboundEv : ∀ᶠ n in atTop, a n ≤ q ^ (n + 1) := by
    filter_upwards [hev0] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    rw [abs_mul, abs_pow, abs_of_nonneg (hnonneg n)] at hn
    have hrt : 0 < |t| ^ (n + 1) := pow_pos hrpos _
    have hdiv : a n < 1 / |t| ^ (n + 1) := (lt_div_iff₀ hrt).mpr hn
    have h2 : (1 : ℝ) / |t| ^ (n + 1) = q ^ (n + 1) := by
      dsimp [q]
      rw [one_div, inv_pow]
    rw [h2] at hdiv
    exact le_of_lt hdiv
  obtain ⟨N, hN⟩ := eventually_atTop.mp hboundEv
  let P : ℝ := ∑ k ∈ Finset.range N, a k
  have hSbound : ∀ᶠ n in atTop, (∑ k ∈ Finset.range n, a k) ≤ P + q / (1 - q) := by
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [hm, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range m, a (N + x) ≤
        ∑ x ∈ Finset.range m, q ^ (x + 1) := by
      apply Finset.sum_le_sum
      intro x _
      have hNx : a (N + x) ≤ q ^ (N + x + 1) := hN (N + x) (Nat.le_add_right N x)
      have hqle : q ^ (N + x + 1) ≤ q ^ (x + 1) := by
        have hqN : q ^ N ≤ 1 := pow_le_one₀ hq0 hq1.le
        calc q ^ (N + x + 1) = q ^ (x + 1) * q ^ N := by
              rw [← pow_add]; congr 1; omega
          _ ≤ q ^ (x + 1) * 1 := by
              exact mul_le_mul_of_nonneg_left hqN (pow_nonneg hq0 _)
          _ = q ^ (x + 1) := by ring
      exact le_trans hNx hqle
    have hgeom := sum_range_pow_succ_le hq0 hq1 m
    calc P + ∑ x ∈ Finset.range m, a (N + x)
        ≤ P + ∑ x ∈ Finset.range m, q ^ (x + 1) := by linarith
      _ ≤ P + q / (1 - q) := by linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp hSbound
  obtain ⟨N0, hN0⟩ := hpsub (P + q / (1 - q) + 1)
  let n : ℕ := max M N0
  have h1 : (∑ k ∈ Finset.range n, a k) ≤ P + q / (1 - q) :=
    hM n (le_max_left M N0)
  have h2 : (∑ k ∈ Finset.range N0, a k) ≤ ∑ k ∈ Finset.range n, a k :=
    hmono (le_max_right M N0)
  linarith

private lemma not_convergesAt6_of_not_mem {a : ℕ → ℝ}
    (hdec : IsDecreasing6 a) (hlim : HasLimitZero6 a)
    (hpsub : PartialSumsUnbounded6 a) {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 2) :
    ¬ convergesAt6 a x := by
  have hx' : x < 0 ∨ 2 ≤ x := by
    simpa only [Set.mem_Ico, not_and_or, not_le, not_lt] using hx
  rcases hx' with hxneg | hxge2
  · have ht : 1 < |x - 1| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have hdiv := diverges_of_abs_gt_one hdec hlim hpsub (t := x - 1) ht
    simpa [convergesAt6] using hdiv
  · rcases lt_or_eq_of_le hxge2 with hxgt | hxeq
    · have ht : 1 < |x - 1| := by
        rw [abs_of_pos (by linarith)]
        linarith
      have hdiv := diverges_of_abs_gt_one hdec hlim hpsub (t := x - 1) ht
      simpa [convergesAt6] using hdiv
    · subst hxeq
      exact not_convergesAt6_at_two hdec hlim hpsub

theorem p6 : p6_stmt := by
  intro a hdec hlim hpsub x
  constructor
  · intro hconv
    by_contra hmem
    exact not_convergesAt6_of_not_mem hdec hlim hpsub hmem hconv
  · intro hmem
    have hx : 0 ≤ x ∧ x < 2 := by simpa [Set.mem_Ico] using hmem
    by_cases hx0 : x = 0
    · subst hx0
      exact convergesAt6_zero hdec hlim
    · have hpos : 0 < x := lt_of_le_of_ne hx.1 (by intro h0; exact hx0 h0.symm)
      exact convergesAt6_of_pos_lt_two hdec hlim hpos hx.2

end

end awesome_exams.ma127.final.y2024_spring.p6
