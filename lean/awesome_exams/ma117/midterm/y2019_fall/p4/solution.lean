module

public import awesome_exams.ma117.midterm.y2019_fall.p4.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p4

@[expose] public section

open Filter Topology MeasureTheory

theorem p4_1 : p4_1_stmt := by
  have hs5 : Continuous (fun x : ℝ => Real.sin (5 * x)) := by fun_prop
  have hid : Continuous (fun x : ℝ => x) := continuous_id
  have hp2 : Continuous (fun x : ℝ => x ^ 2 + 2 * x + 2) := by fun_prop
  have hadd : Continuous (fun x : ℝ => x + 3) := by fun_prop
  have hcont : ContinuousAt
      (fun x : ℝ => Real.sin (5 * x) / x + (x ^ 2 + 2 * x + 2) / (x + 3)) 1 :=
    (hs5.continuousAt.div hid.continuousAt one_ne_zero).add
      (hp2.continuousAt.div hadd.continuousAt (by norm_num))
  have ht : Tendsto
      (fun x : ℝ => Real.sin (5 * x) / x + (x ^ 2 + 2 * x + 2) / (x + 3))
      (𝓝[≠] (1 : ℝ)) (𝓝 (Real.sin (5 * (1 : ℝ)) / 1 + ((1 : ℝ) ^ 2 + 2 * 1 + 2) / (1 + 3))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hval : Real.sin (5 * (1 : ℝ)) / 1 + ((1 : ℝ) ^ 2 + 2 * 1 + 2) / (1 + 3) =
      Real.sin 5 + 5 / 4 := by
    norm_num
  rw [hval] at ht
  refine ht.congr' ?_
  have hne : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), x ≠ 1 := self_mem_nhdsWithin
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝[≠] (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [hne, hmem] with x hx hxgt
  simp only [Set.mem_Ioi] at hxgt
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hx3 : x + 3 ≠ 0 := by linarith
  have hx12 : x ^ 2 + 2 * x - 3 ≠ 0 := by
    rw [show x ^ 2 + 2 * x - 3 = (x - 1) * (x + 3) by ring]
    exact mul_ne_zero hx1 hx3
  have heq2 : (x ^ 3 + x ^ 2 - 2) / (x ^ 2 + 2 * x - 3) =
      (x ^ 2 + 2 * x + 2) / (x + 3) := by
    rw [div_eq_div_iff hx12 hx3]
    ring
  rw [heq2]

private lemma integral_F : (∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2)) = Real.pi / 4 := by
  calc
    (∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2)) =
        ∫ x in Real.sin 0..Real.sin (Real.pi / 2), Real.sqrt (1 - x ^ 2) := by
      rw [Real.sin_zero, Real.sin_pi_div_two]
    _ = ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - Real.sin x ^ 2) * Real.cos x := by
      simpa [Function.comp_def] using
        (intervalIntegral.integral_comp_mul_deriv
          (fun x _ => Real.hasDerivAt_sin x)
          (by fun_prop : ContinuousOn Real.cos (Set.uIcc (0 : ℝ) (Real.pi / 2)))
          (by fun_prop : Continuous fun x : ℝ => Real.sqrt (1 - x ^ 2))).symm
    _ = ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hx
      change Real.sqrt (1 - Real.sin x ^ 2) * Real.cos x = Real.cos x ^ 2
      rw [← Real.cos_eq_sqrt_one_sub_sin_sq (by linarith [hx.1, Real.pi_pos]) hx.2]
      ring
    _ = Real.pi / 4 := by
      rw [integral_cos_sq, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_zero, Real.cos_zero]
      ring

theorem p4_2 : p4_2_stmt := by
  set F : ℝ → ℝ := fun x => Real.sqrt (1 - x ^ 2) with hFdef
  have hFcont : Continuous F := by
    rw [hFdef]
    exact Real.continuous_sqrt.comp (by fun_prop)
  have hFanti : AntitoneOn F (Set.Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    rw [hFdef]
    exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2, hy.1, hy.2])
  set I : ℝ := ∫ x in (0 : ℝ)..1, F x with hIdef
  have hI : I = Real.pi / 4 := integral_F
  have hmain : ∀ᶠ n : ℕ in atTop,
      ((1 / (n : ℝ)) * (Finset.Icc 1 n).sum
        (fun k : ℕ => Real.sqrt (1 - ((k : ℝ) / (n : ℝ)) ^ 2))) ∈
        Set.Icc (I - 1 / (n : ℝ)) I := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
    set a : ℕ → ℝ := fun k => (k : ℝ) / (n : ℝ) with hadef
    have ha0 : a 0 = 0 := by simp [hadef]
    have han : a n = 1 := by simp [hadef, hn0]
    have ha_step : ∀ k : ℕ, a (k + 1) - a k = 1 / (n : ℝ) := by
      intro k
      rw [hadef]
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have ha_mem : ∀ k : ℕ, k ≤ n → a k ∈ Set.Icc (0 : ℝ) 1 := by
      intro k hk
      constructor
      · dsimp [a]
        positivity
      · dsimp [a]
        rw [div_le_one hnR]
        exact_mod_cast hk
    have hint : ∀ k < n, IntervalIntegrable F volume (a k) (a (k + 1)) :=
      fun k _ => hFcont.intervalIntegrable _ _
    have hsum_int : (∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), F x) =
        ∫ x in (0 : ℝ)..1, F x := by
      have h := intervalIntegral.sum_integral_adjacent_intervals hint
      rw [ha0, han] at h
      exact h
    have hreindex : (Finset.Icc 1 n).sum (fun k : ℕ => F ((k : ℝ) / (n : ℝ))) =
        (Finset.range n).sum (fun k : ℕ => F (a (k + 1))) := by
      have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
        ext k
        simp
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      simp [hadef, Nat.cast_add, Nat.add_comm]
    have hbound : ∀ k ∈ Finset.range n,
        (1 / (n : ℝ)) * F (a (k + 1)) ≤ (∫ x in a k..a (k + 1), F x) ∧
        (∫ x in a k..a (k + 1), F x) ≤ (1 / (n : ℝ)) * F (a k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hab : a k ≤ a (k + 1) := by
        dsimp [a]
        gcongr
        omega
      have hsub : Set.Icc (a k) (a (k + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
        intro x hx
        exact ⟨le_trans (ha_mem k (by omega)).1 hx.1,
          le_trans hx.2 (ha_mem (k + 1) (by omega)).2⟩
      constructor
      · have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
          ((continuous_const : Continuous fun _ : ℝ => F (a (k + 1))).intervalIntegrable _ _)
          (hFcont.intervalIntegrable _ _)
          (fun x hx => hFanti (hsub hx) (ha_mem (k + 1) (by omega)) hx.2)
        rw [intervalIntegral.integral_const, smul_eq_mul, ha_step k] at hmono
        exact hmono
      · have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
          (hFcont.intervalIntegrable _ _)
          ((continuous_const : Continuous fun _ : ℝ => F (a k)).intervalIntegrable _ _)
          (fun x hx => hFanti (ha_mem k (by omega)) (hsub hx) hx.1)
        rw [intervalIntegral.integral_const, smul_eq_mul, ha_step k] at hmono
        exact hmono
    have hsum_lo : (Finset.range n).sum (fun k : ℕ => (1 / (n : ℝ)) * F (a (k + 1))) ≤
        ∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), F x :=
      Finset.sum_le_sum (fun k hk => (hbound k hk).1)
    have hsum_hi : (∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), F x) ≤
        (Finset.range n).sum (fun k : ℕ => (1 / (n : ℝ)) * F (a k)) :=
      Finset.sum_le_sum (fun k hk => (hbound k hk).2)
    rw [hsum_int, ← Finset.mul_sum] at hsum_lo hsum_hi
    rw [← hreindex] at hsum_lo
    have htele : (Finset.range n).sum (fun k : ℕ => F (a k)) -
        (Finset.range n).sum (fun k : ℕ => F (a (k + 1))) = 1 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub', ha0, han]
      norm_num [hFdef]
    have hR_eq : (1 / (n : ℝ)) * (Finset.Icc 1 n).sum
        (fun k : ℕ => Real.sqrt (1 - ((k : ℝ) / (n : ℝ)) ^ 2)) =
        (1 / (n : ℝ)) * (Finset.range n).sum (fun k : ℕ => F (a (k + 1))) := by
      exact congrArg (fun z : ℝ => (1 / (n : ℝ)) * z) hreindex
    rw [hR_eq]
    constructor
    · have hmul := congrArg (fun z : ℝ => (1 / (n : ℝ)) * z) htele
      simp only [mul_sub, mul_one] at hmul
      linarith [hsum_hi, hmul]
    · linarith
  have hg : Tendsto (fun n : ℕ => I - 1 / (n : ℝ)) atTop (𝓝 I) := by
    have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hc : Tendsto (fun _ : ℕ => I) atTop (𝓝 I) := tendsto_const_nhds
    simpa only [sub_zero] using hc.sub h0
  rw [hI] at hg hmain
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds ?_ ?_
  · filter_upwards [hmain] with n hn using hn.1
  · filter_upwards [hmain] with n hn using hn.2

end

end awesome_exams.ma117.midterm.y2019_fall.p4
