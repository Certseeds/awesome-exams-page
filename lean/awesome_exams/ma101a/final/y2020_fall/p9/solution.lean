module

public import awesome_exams.ma101a.final.y2020_fall.p9.statement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2020_fall.p9

open MeasureTheory Set Filter
open scoped Topology BigOperators

public section

private noncomputable def K (n : ℕ) (x : ℝ) : ℝ :=
  2 * (n : ℝ) * x * (1 - x ^ 2) ^ (n - 1)

private lemma K_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => -((1 - y ^ 2) ^ n)) (K n x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    convert h using 1
    ring
  have hpow := h1.pow n
  have hneg := hpow.neg
  convert hneg using 1
  unfold K
  ring

private lemma K_cont (n : ℕ) : Continuous (K n) := by
  unfold K
  fun_prop

private lemma integral_K_zero (n : ℕ) (c : ℝ) :
    (∫ x in (0 : ℝ)..c, K n x) = 1 - (1 - c ^ 2) ^ n := by
  have hint : IntervalIntegrable (K n) volume (0 : ℝ) c := (K_cont n).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ => -((1 - y ^ 2) ^ n)) (f' := K n)
    (fun x _ => K_deriv n x) hint
  rw [h]
  ring_nf

private lemma integral_K_tail (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    (∫ x in c..1, K n x) = (1 - c ^ 2) ^ n := by
  have hne : n ≠ 0 := by omega
  have hint : IntervalIntegrable (K n) volume c 1 := (K_cont n).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ => -((1 - y ^ 2) ^ n)) (f' := K n)
    (fun x _ => K_deriv n x) hint
  rw [h]
  simp [hne]

private lemma integral_K_one (n : ℕ) (hn : 1 ≤ n) :
    (∫ x in (0 : ℝ)..1, K n x) = 1 := by
  have hne : n ≠ 0 := by omega
  have hint : IntervalIntegrable (K n) volume (0 : ℝ) 1 := (K_cont n).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ => -((1 - y ^ 2) ^ n)) (f' := K n)
    (fun x _ => K_deriv n x) hint
  rw [h]
  simp [hne]

private lemma K_nonneg (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ K n x := by
  unfold K
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h2 : 0 ≤ (1 - x ^ 2) ^ (n - 1) := pow_nonneg h1 _
  positivity

/-- 第 9 题：利用 $\int_0^1 K_n=1$，将积分差拆成 $[0,\delta]$ 与 $[\delta,1]$，
前者由 $f$ 在 $0$ 处连续控制，后者由 $(1-\delta^2)^n\to0$ 控制。 -/
theorem p9 : p9_stmt := by
  intro f hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2pos : 0 < ε / 2 := half_pos hε
  have hcont0 : ContinuousWithinAt f (Set.Icc (0 : ℝ) 1) 0 :=
    hf.continuousWithinAt (by simp)
  obtain ⟨δc, hδcpos, hδc⟩ :=
    (Metric.continuousWithinAt_iff.mp hcont0) (ε / 2) hε2pos
  let δ : ℝ := min (δc / 2) 1
  have hδpos : 0 < δ := by
    have h1 : 0 < δc / 2 := half_pos hδcpos
    exact lt_min h1 zero_lt_one
  have hδle1 : δ ≤ 1 := min_le_right _ _
  have hδltδc : δ < δc := by
    have h1 : δ ≤ δc / 2 := min_le_left _ _
    linarith
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδpos
  -- $f$ 在 $[0,1]$ 上有界
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let M : ℝ := 2 * max C 0
  have hM_nonneg : 0 ≤ M := by positivity
  have hf_bdd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - f 0| ≤ M := by
    intro x hx
    have hx0 : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
    have h1 : |f x| ≤ max C 0 := le_trans (by simpa [Real.norm_eq_abs] using hC x hx)
      (le_max_left C 0)
    have h2 : |f 0| ≤ max C 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hC 0 hx0) (le_max_left C 0)
    calc
      |f x - f 0| ≤ |f x| + |f 0| := abs_sub _ _
      _ ≤ max C 0 + max C 0 := add_le_add h1 h2
      _ = M := by dsimp [M]; ring
  have hcont_prod (n : ℕ) :
      ContinuousOn (fun x : ℝ => K n x * f x) (Set.Icc (0 : ℝ) 1) := by
    have h := (K_cont n).continuousOn.mul hf
    exact h.congr (by intro x _; rw [Pi.mul_apply])
  have hcont_f0 (n : ℕ) :
      ContinuousOn (fun x : ℝ => K n x * f 0) (Set.Icc (0 : ℝ) 1) := by
    have h : ContinuousOn (K n * fun _ : ℝ => f 0) (Set.Icc (0 : ℝ) 1) :=
      (K_cont n).continuousOn.mul (continuousOn_const (c := f 0))
    exact h.congr (by intro x _; rw [Pi.mul_apply])
  have hcont_diff_base (n : ℕ) :
      ContinuousOn (fun x : ℝ => K n x * (f x - f 0)) (Set.Icc (0 : ℝ) 1) := by
    have h3 : ContinuousOn (fun x : ℝ => K n x * f x - K n x * f 0) (Set.Icc (0 : ℝ) 1) := by
      have h := (hcont_prod n).sub (hcont_f0 n)
      exact h.congr (by intro x _; rw [Pi.sub_apply])
    exact h3.congr (by intro x _; ring)
  -- 对每个 $n\ge1$，$\int_0^1 K_n f - f(0)=\int_0^1 K_n(f-f(0))$
  have hdiff_int : ∀ n : ℕ, 1 ≤ n →
      (∫ x in (0 : ℝ)..1, K n x * f x) - f 0
        = ∫ x in (0 : ℝ)..1, K n x * (f x - f 0) := by
    intro n hn
    have hcont_f : ContinuousOn (fun x : ℝ => K n x * (f x - f 0)) (Set.uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hcont_diff_base n
    have hint1 : IntervalIntegrable (fun x : ℝ => K n x * (f x - f 0)) volume 0 1 :=
      hcont_f.intervalIntegrable
    have hint2 : IntervalIntegrable (fun x : ℝ => K n x * f x) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hcont_prod n
    have hint3 : IntervalIntegrable (fun x : ℝ => K n x * f 0) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hcont_f0 n
    have h1 : (∫ x in (0 : ℝ)..1, K n x * (f x - f 0))
        = (∫ x in (0 : ℝ)..1, K n x * f x) - (∫ x in (0 : ℝ)..1, K n x * f 0) := by
      rw [← intervalIntegral.integral_sub hint2 hint3]
      apply intervalIntegral.integral_congr
      intro x _
      ring
    have h2 : (∫ x in (0 : ℝ)..1, K n x * f 0) = f 0 := by
      rw [intervalIntegral.integral_mul_const, integral_K_one n hn, one_mul]
    rw [h1, h2]
  -- 拆分并估计
  have hfirst_bound : ∀ n : ℕ, 1 ≤ n →
      ‖∫ x in (0 : ℝ)..δ, K n x * (f x - f 0)‖ ≤ ε / 2 := by
    intro n hn
    have hcont : ContinuousOn (fun x : ℝ => K n x * (f x - f 0)) (Set.uIcc (0 : ℝ) δ) := by
      rw [uIcc_of_le hδ_nonneg]
      exact (hcont_diff_base n).mono (Set.Icc_subset_Icc le_rfl hδle1)
    have hint : IntervalIntegrable (fun x : ℝ => K n x * (f x - f 0)) volume 0 δ :=
      hcont.intervalIntegrable
    have hcont_bound : IntervalIntegrable (fun x : ℝ => (ε / 2) * K n x) volume 0 δ :=
      ((continuous_const.mul (K_cont n))).intervalIntegrable _ _
    have hpoint : ∀ x ∈ Set.Ioc (0 : ℝ) δ,
        ‖K n x * (f x - f 0)‖ ≤ (ε / 2) * K n x := by
      intro x hx
      have hxmem : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt hx.1, le_trans hx.2 hδle1⟩
      have hKnn : 0 ≤ K n x := K_nonneg n hxmem.1 hxmem.2
      have hfx_close : |f x - f 0| ≤ ε / 2 := by
        have hdist_c : dist x 0 < δc := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt hx.1)]
          exact lt_of_le_of_lt hx.2 hδltδc
        have hd := hδc hxmem hdist_c
        rw [Real.dist_eq] at hd
        exact le_of_lt hd
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hKnn]
      calc
        K n x * |f x - f 0| ≤ K n x * (ε / 2) :=
          mul_le_mul_of_nonneg_left hfx_close hKnn
        _ = (ε / 2) * K n x := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hδ_nonneg
      (Eventually.of_forall fun x hx => hpoint x hx) hcont_bound
    have hKint := integral_K_zero n δ
    have hpow_nonneg : 0 ≤ (1 - δ ^ 2) ^ n := by
      apply pow_nonneg
      nlinarith [hδ_nonneg, hδle1]
    calc
      ‖∫ x in (0 : ℝ)..δ, K n x * (f x - f 0)‖
          ≤ ∫ x in (0 : ℝ)..δ, (ε / 2) * K n x := hnorm
      _ = (ε / 2) * ∫ x in (0 : ℝ)..δ, K n x := by
          rw [intervalIntegral.integral_const_mul]
      _ = (ε / 2) * (1 - (1 - δ ^ 2) ^ n) := by rw [hKint]
      _ ≤ ε / 2 := by nlinarith
  -- 尾部估计
  have htail_point : ∀ (n : ℕ), 1 ≤ n → ∀ x ∈ Set.Ioc δ 1,
      ‖K n x * (f x - f 0)‖ ≤ M * K n x := by
    intro n hn x hx
    have hxmem : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans hδ_nonneg (le_of_lt hx.1), hx.2⟩
    have hKnn : 0 ≤ K n x := K_nonneg n hxmem.1 hxmem.2
    have hMnn : 0 ≤ M := hM_nonneg
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hKnn]
    have := hf_bdd x hxmem
    calc
      K n x * |f x - f 0| ≤ K n x * M := mul_le_mul_of_nonneg_left this hKnn
      _ = M * K n x := by ring
  have htail_bound : ∀ n : ℕ, 1 ≤ n →
      ‖∫ x in δ..1, K n x * (f x - f 0)‖ ≤ M * (1 - δ ^ 2) ^ n := by
    intro n hn
    have hint : IntervalIntegrable (fun x : ℝ => M * K n x) volume δ 1 :=
      ((continuous_const.mul (K_cont n))).intervalIntegrable _ _
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hδle1
      (Eventually.of_forall fun x hx => htail_point n hn x hx) hint
    have hKtail := integral_K_tail n hn δ
    calc
      ‖∫ x in δ..1, K n x * (f x - f 0)‖ ≤ ∫ x in δ..1, M * K n x := hnorm
      _ = M * ∫ x in δ..1, K n x := by rw [intervalIntegral.integral_const_mul]
      _ = M * (1 - δ ^ 2) ^ n := by rw [hKtail]
  -- 选择 $N$ 使尾部项 $<\varepsilon/2$
  have hgeom : Tendsto (fun n : ℕ => M * (1 - δ ^ 2) ^ n) atTop (𝓝 0) := by
    have h0 : 0 ≤ 1 - δ ^ 2 := by nlinarith [hδ_nonneg, hδle1]
    have h1 : 1 - δ ^ 2 < 1 := by
      have hδ2 : 0 < δ ^ 2 := pow_pos hδpos 2
      linarith
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - δ ^ 2) h0 h1
    simpa using hp.const_mul M
  have hevent := hgeom.eventually (Iio_mem_nhds hε2pos)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hevent
  refine ⟨max N0 1, ?_⟩
  intro n hn
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have htail_lt : ‖∫ x in δ..1, K n x * (f x - f 0)‖ < ε / 2 :=
    lt_of_le_of_lt (htail_bound n hn1) (hN0 n hnN0)
  have hfirst_le := hfirst_bound n hn1
  have hsplit :
      (∫ x in (0 : ℝ)..1, K n x * (f x - f 0))
        = (∫ x in (0 : ℝ)..δ, K n x * (f x - f 0))
          + ∫ x in δ..1, K n x * (f x - f 0) := by
    have hc1 : ContinuousOn (fun x : ℝ => K n x * (f x - f 0)) (Set.uIcc (0 : ℝ) δ) := by
      rw [uIcc_of_le hδ_nonneg]
      exact (hcont_diff_base n).mono (Set.Icc_subset_Icc le_rfl hδle1)
    have hc2 : ContinuousOn (fun x : ℝ => K n x * (f x - f 0)) (Set.uIcc δ 1) := by
      rw [uIcc_of_le hδle1]
      exact (hcont_diff_base n).mono (Set.Icc_subset_Icc hδ_nonneg le_rfl)
    exact (intervalIntegral.integral_add_adjacent_intervals
      hc1.intervalIntegrable hc2.intervalIntegrable).symm
  have hmain : ‖(∫ x in (0 : ℝ)..1, K n x * f x) - f 0‖ < ε := by
    rw [hdiff_int n hn1, hsplit]
    calc
      ‖(∫ x in (0 : ℝ)..δ, K n x * (f x - f 0))
          + ∫ x in δ..1, K n x * (f x - f 0)‖
          ≤ ‖∫ x in (0 : ℝ)..δ, K n x * (f x - f 0)‖
              + ‖∫ x in δ..1, K n x * (f x - f 0)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hfirst_le htail_lt
      _ = ε := by norm_num
  simpa [K, Real.dist_eq, Real.norm_eq_abs] using hmain

end

end awesome_exams.ma101a.final.y2020_fall.p9
