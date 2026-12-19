module

public import awesome_exams.ma101a.final.y2024_fall.p6.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2024_fall.p6

open Filter
open scoped Topology BigOperators

public section

/-- 第 6 题的积分核 $K_n(x)=n\sin x\cos^{n-1}x$。 -/
private noncomputable def K (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * Real.sin x * (Real.cos x) ^ (n - 1)

/-- $K_n$ 在 $\mathbb{R}$ 上连续。 -/
private lemma K_continuous (n : ℕ) : Continuous (K n) := by
  unfold K
  fun_prop

/-- $K_n(x)\ge0$ 当 $x\in[0,\pi/2]$。 -/
private lemma K_nonneg (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    0 ≤ K n x := by
  unfold K
  have hsin : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  have hcos : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos, hx0]) (by linarith [Real.pi_pos, hxpi])
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hsin) (pow_nonneg hcos _)

/-- $-\cos^n x$ 的导数为 $K_n(x)$。 -/
private lemma hasDerivAt_neg_cos_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => -((Real.cos y) ^ n)) (K n x) x := by
  have h := ((Real.hasDerivAt_cos x).pow n).neg
  convert h using 1
  unfold K
  ring

/-- $K_n$ 的任一区间积分：$\int_a^b K_n(x)\,dx=-\cos^n b+\cos^n a$。 -/
private lemma integral_neg_cos_pow (n : ℕ) (a b : ℝ) :
    ∫ x in a..b, K n x = -((Real.cos b) ^ n) + (Real.cos a) ^ n := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => -((Real.cos y) ^ n)) (K n x) x :=
    fun x _ => hasDerivAt_neg_cos_pow n x
  have hint : IntervalIntegrable (K n) MeasureTheory.volume a b :=
    (K_continuous n).intervalIntegrable a b
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [neg_sub] using h

/-- $\int_0^b K_n(x)\,dx=1-\cos^n b$。 -/
private lemma integral_zero_to (n : ℕ) (b : ℝ) :
    ∫ x in (0 : ℝ)..b, K n x = 1 - (Real.cos b) ^ n := by
  rw [integral_neg_cos_pow n 0 b, Real.cos_zero, one_pow]
  ring

/-- 对 $n\ge1$，$\int_a^{\pi/2}K_n(x)\,dx=\cos^n a$。 -/
private lemma integral_tail (n : ℕ) (hn : 1 ≤ n) (a : ℝ) :
    ∫ x in a..(Real.pi / 2), K n x = (Real.cos a) ^ n := by
  rw [integral_neg_cos_pow n a (Real.pi / 2), Real.cos_pi_div_two]
  have hn0 : n ≠ 0 := by omega
  rw [zero_pow hn0]
  ring

/-- 第 6 题：若 $f$ 在 $[0,\frac{\pi}{2}]$ 上连续，则
$$\lim_{n\to\infty}\int_0^{\frac{\pi}{2}}
n\sin x\cos^{n-1}x\,f(x)\,dx=f(0).$$

证明：$K_n\ge0$ 且 $\int_0^{\pi/2}K_n=1$，并且对 $0<\delta<\pi/2$，
$\int_\delta^{\pi/2}K_n=\cos^n\delta\to0$。给定 $\varepsilon>0$，由 $f$ 在 $0$ 的右连续性
取 $\delta>0$ 使 $|f(x)-f(0)|<\varepsilon/2$ 对 $x\in[0,\delta]$ 成立；把积分拆为
$[0,\delta]$ 与 $[\delta,\pi/2]$。第一段被 $\frac{\varepsilon}{2}\int_0^\delta K_n
\le\frac{\varepsilon}{2}$ 控制；第二段由 $f$ 的有界性被
$2D\cos^n\delta\to0$ 控制。于是极限为 $f(0)$。 -/
theorem p6 : p6_stmt := by
  intro f hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpi2pos : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi2nonneg : 0 ≤ Real.pi / 2 := le_of_lt hpi2pos
  have hcont0 : ContinuousWithinAt f (Set.Icc (0 : ℝ) (Real.pi / 2)) 0 :=
    hf 0 ⟨le_rfl, hpi2nonneg⟩
  have hcont_iff := (Metric.continuousWithinAt_iff
    (f := f) (a := (0 : ℝ)) (s := Set.Icc (0 : ℝ) (Real.pi / 2))).mp hcont0
  obtain ⟨δc, hδcpos, hδc⟩ := hcont_iff (ε / 2) (by linarith)
  let δ : ℝ := min (δc / 2) (Real.pi / 4)
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδpos
  have hδ_lt_δc : δ < δc := by
    calc
      δ ≤ δc / 2 := min_le_left _ _
      _ < δc := by linarith
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_right _ _
  have hδ_le_pi2 : δ ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hf_bound : ∀ x ∈ Set.Icc (0 : ℝ) δ, |f x - f 0| < ε / 2 := by
    intro x hx
    have hxmem : x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨hx.1, le_trans hx.2 hδ_le_pi2⟩
    have hdist : dist x 0 < δc := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact lt_of_le_of_lt hx.2 hδ_lt_δc
    have hd := hδc hxmem hdist
    simpa [Real.dist_eq] using hd
  obtain ⟨C0, hC0⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi / 2)).exists_bound_of_continuousOn hf
  let D : ℝ := max C0 0
  have hD_nonneg : 0 ≤ D := le_max_right _ _
  have hf_abs_le : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |f x| ≤ D := by
    intro x hx
    have h := hC0 x hx
    rw [Real.norm_eq_abs] at h
    exact le_trans h (le_max_left _ _)
  have hcosδ_nonneg : 0 ≤ Real.cos δ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos, hδ_nonneg]) (by linarith [Real.pi_pos, hδ_le_pi2])
  have hcosδ_lt_one : Real.cos δ < 1 := by
    have hsinpos : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδpos (by linarith [Real.pi_pos, hδ_le_pi4])
    have hsq := Real.sin_sq_add_cos_sq δ
    have hc2 : (Real.cos δ) ^ 2 < 1 := by
      nlinarith [sq_pos_of_pos hsinpos]
    by_contra hge
    have h1 : 1 ≤ Real.cos δ := not_lt.mp hge
    nlinarith [sq_nonneg (Real.cos δ - 1)]
  have hlimcos : Tendsto (fun n : ℕ => 2 * D * (Real.cos δ) ^ n) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hcosδ_nonneg hcosδ_lt_one
    simpa using hp.const_mul (2 * D)
  have htail_ev : ∀ᶠ n : ℕ in atTop, 2 * D * (Real.cos δ) ^ n < ε / 2 :=
    hlimcos.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  rw [Filter.eventually_atTop] at htail_ev
  obtain ⟨N, hN⟩ := htail_ev
  refine ⟨max N 1, ?_⟩
  intro n hn
  change dist (∫ x in (0 : ℝ)..(Real.pi / 2), K n x * f x) (f 0) < ε
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn0 : n ≠ 0 := by omega
  have hKcont : Continuous (K n) := K_continuous n
  have hf_sub1 : ContinuousOn f (Set.Icc (0 : ℝ) δ) := by
    apply hf.mono
    intro x hx
    exact ⟨hx.1, le_trans hx.2 hδ_le_pi2⟩
  have hf_sub2 : ContinuousOn f (Set.Icc δ (Real.pi / 2)) := by
    apply hf.mono
    intro x hx
    exact ⟨le_trans hδ_nonneg hx.1, hx.2⟩
  have hKfull_cont : ContinuousOn (fun x : ℝ => K n x * f x)
      (Set.Icc (0 : ℝ) (Real.pi / 2)) := hKcont.continuousOn.mul hf
  have hKfull_int : IntervalIntegrable (fun x : ℝ => K n x * f x)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    hKfull_cont.intervalIntegrable_of_Icc hpi2nonneg
  have hKconst_cont : ContinuousOn (fun x : ℝ => K n x * f 0)
      (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
    hKcont.continuousOn.mul continuousOn_const
  have hKconst_int : IntervalIntegrable (fun x : ℝ => K n x * f 0)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    hKconst_cont.intervalIntegrable_of_Icc hpi2nonneg
  have hK_total : (∫ x in (0 : ℝ)..(Real.pi / 2), K n x) = 1 := by
    rw [integral_neg_cos_pow n 0 (Real.pi / 2), Real.cos_pi_div_two, Real.cos_zero,
      zero_pow hn0, one_pow]
    ring
  have hK_const : (∫ x in (0 : ℝ)..(Real.pi / 2), K n x * f 0) = f 0 := by
    rw [intervalIntegral.integral_mul_const, hK_total, one_mul]
  have hId : (∫ x in (0 : ℝ)..(Real.pi / 2), K n x * f x) - f 0 =
      ∫ x in (0 : ℝ)..(Real.pi / 2), K n x * (f x - f 0) := by
    calc
      (∫ x in (0 : ℝ)..(Real.pi / 2), K n x * f x) - f 0
          = (∫ x in (0 : ℝ)..(Real.pi / 2), K n x * f x) -
              ∫ x in (0 : ℝ)..(Real.pi / 2), K n x * f 0 := by
                rw [hK_const]
      _ = ∫ x in (0 : ℝ)..(Real.pi / 2), K n x * f x - K n x * f 0 :=
            (intervalIntegral.integral_sub hKfull_int hKconst_int).symm
      _ = ∫ x in (0 : ℝ)..(Real.pi / 2), K n x * (f x - f 0) := by
            apply intervalIntegral.integral_congr
            intro x _
            ring
  have hg1_cont : ContinuousOn (fun x : ℝ => K n x * (f x - f 0))
      (Set.Icc (0 : ℝ) δ) :=
    hKcont.continuousOn.mul (hf_sub1.sub continuousOn_const)
  have hg1_int : IntervalIntegrable (fun x : ℝ => K n x * (f x - f 0))
      MeasureTheory.volume 0 δ :=
    hg1_cont.intervalIntegrable_of_Icc hδ_nonneg
  have hg2_cont : ContinuousOn (fun x : ℝ => K n x * (f x - f 0))
      (Set.Icc δ (Real.pi / 2)) :=
    hKcont.continuousOn.mul (hf_sub2.sub continuousOn_const)
  have hg2_int : IntervalIntegrable (fun x : ℝ => K n x * (f x - f 0))
      MeasureTheory.volume δ (Real.pi / 2) :=
    hg2_cont.intervalIntegrable_of_Icc hδ_le_pi2
  have hsplit : (∫ x in (0 : ℝ)..(Real.pi / 2), K n x * (f x - f 0)) =
      (∫ x in (0 : ℝ)..δ, K n x * (f x - f 0)) +
        ∫ x in δ..(Real.pi / 2), K n x * (f x - f 0) :=
    (intervalIntegral.integral_add_adjacent_intervals hg1_int hg2_int).symm
  have hIeq : (∫ x in (0 : ℝ)..(Real.pi / 2), K n x * f x) - f 0 =
      (∫ x in (0 : ℝ)..δ, K n x * (f x - f 0)) +
        ∫ x in δ..(Real.pi / 2), K n x * (f x - f 0) := by
    rw [hId, hsplit]
  have hK_0δ_le : (∫ x in (0 : ℝ)..δ, K n x) ≤ 1 := by
    rw [integral_zero_to n δ]
    have hcp : 0 ≤ (Real.cos δ) ^ n := pow_nonneg hcosδ_nonneg n
    linarith
  have hfirst : |∫ x in (0 : ℝ)..δ, K n x * (f x - f 0)| ≤ ε / 2 := by
    have hcont_left : ContinuousOn (fun x : ℝ => K n x * |f x - f 0|)
        (Set.Icc (0 : ℝ) δ) :=
      hKcont.continuousOn.mul (hf_sub1.sub continuousOn_const).abs
    have hleft_int : IntervalIntegrable (fun x : ℝ => K n x * |f x - f 0|)
        MeasureTheory.volume 0 δ :=
      hcont_left.intervalIntegrable_of_Icc hδ_nonneg
    have hright_cont : ContinuousOn (fun x : ℝ => K n x * (ε / 2))
        (Set.Icc (0 : ℝ) δ) :=
      hKcont.continuousOn.mul continuousOn_const
    have hright_int : IntervalIntegrable (fun x : ℝ => K n x * (ε / 2))
        MeasureTheory.volume 0 δ :=
      hright_cont.intervalIntegrable_of_Icc hδ_nonneg
    calc
      |∫ x in (0 : ℝ)..δ, K n x * (f x - f 0)|
          ≤ ∫ x in (0 : ℝ)..δ, |K n x * (f x - f 0)| :=
            intervalIntegral.abs_integral_le_integral_abs hδ_nonneg
      _ = ∫ x in (0 : ℝ)..δ, K n x * |f x - f 0| := by
            apply intervalIntegral.integral_congr
            intro x hx
            rw [Set.uIcc_of_le hδ_nonneg] at hx
            change |K n x * (f x - f 0)| = K n x * |f x - f 0|
            rw [abs_mul, abs_of_nonneg
              (K_nonneg n hx.1 (le_trans hx.2 hδ_le_pi2))]
      _ ≤ ∫ x in (0 : ℝ)..δ, K n x * (ε / 2) := by
            refine intervalIntegral.integral_mono_on hδ_nonneg hleft_int hright_int ?_
            intro x hx
            exact mul_le_mul_of_nonneg_left (le_of_lt (hf_bound x hx))
              (K_nonneg n hx.1 (le_trans hx.2 hδ_le_pi2))
      _ = (∫ x in (0 : ℝ)..δ, K n x) * (ε / 2) := by
            rw [intervalIntegral.integral_mul_const]
      _ ≤ 1 * (ε / 2) :=
            mul_le_mul_of_nonneg_right hK_0δ_le (by linarith)
      _ = ε / 2 := by ring
  have hsecond : |∫ x in δ..(Real.pi / 2), K n x * (f x - f 0)| ≤
      2 * D * (Real.cos δ) ^ n := by
    have hcont_left : ContinuousOn (fun x : ℝ => K n x * |f x - f 0|)
        (Set.Icc δ (Real.pi / 2)) :=
      hKcont.continuousOn.mul (hf_sub2.sub continuousOn_const).abs
    have hleft_int : IntervalIntegrable (fun x : ℝ => K n x * |f x - f 0|)
        MeasureTheory.volume δ (Real.pi / 2) :=
      hcont_left.intervalIntegrable_of_Icc hδ_le_pi2
    have hright_cont : ContinuousOn (fun x : ℝ => K n x * (2 * D))
        (Set.Icc δ (Real.pi / 2)) :=
      hKcont.continuousOn.mul continuousOn_const
    have hright_int : IntervalIntegrable (fun x : ℝ => K n x * (2 * D))
        MeasureTheory.volume δ (Real.pi / 2) :=
      hright_cont.intervalIntegrable_of_Icc hδ_le_pi2
    calc
      |∫ x in δ..(Real.pi / 2), K n x * (f x - f 0)|
          ≤ ∫ x in δ..(Real.pi / 2), |K n x * (f x - f 0)| :=
            intervalIntegral.abs_integral_le_integral_abs hδ_le_pi2
      _ = ∫ x in δ..(Real.pi / 2), K n x * |f x - f 0| := by
            apply intervalIntegral.integral_congr
            intro x hx
            rw [Set.uIcc_of_le hδ_le_pi2] at hx
            change |K n x * (f x - f 0)| = K n x * |f x - f 0|
            rw [abs_mul, abs_of_nonneg
              (K_nonneg n (le_trans hδ_nonneg hx.1) hx.2)]
      _ ≤ ∫ x in δ..(Real.pi / 2), K n x * (2 * D) := by
            refine intervalIntegral.integral_mono_on hδ_le_pi2 hleft_int hright_int ?_
            intro x hx
            have hdiff_abs : |f x - f 0| ≤ 2 * D := by
              have hfx : |f x| ≤ D := hf_abs_le x ⟨le_trans hδ_nonneg hx.1, hx.2⟩
              have hf0 : |f 0| ≤ D := hf_abs_le 0 ⟨le_rfl, hpi2nonneg⟩
              calc
                |f x - f 0| ≤ |f x| + |f 0| := abs_sub (f x) (f 0)
                _ ≤ D + D := add_le_add hfx hf0
                _ = 2 * D := by ring
            exact mul_le_mul_of_nonneg_left hdiff_abs
              (K_nonneg n (le_trans hδ_nonneg hx.1) hx.2)
      _ = (∫ x in δ..(Real.pi / 2), K n x) * (2 * D) := by
            rw [intervalIntegral.integral_mul_const]
      _ = (Real.cos δ) ^ n * (2 * D) := by
            rw [integral_tail n hn1 δ]
      _ = 2 * D * (Real.cos δ) ^ n := by ring
  rw [Real.dist_eq, hIeq]
  calc
    |(∫ x in (0 : ℝ)..δ, K n x * (f x - f 0)) +
        ∫ x in δ..(Real.pi / 2), K n x * (f x - f 0)|
        ≤ |∫ x in (0 : ℝ)..δ, K n x * (f x - f 0)| +
            |∫ x in δ..(Real.pi / 2), K n x * (f x - f 0)| := abs_add_le _ _
    _ < ε := by
          have htail_lt : 2 * D * (Real.cos δ) ^ n < ε / 2 := hN n hnN
          linarith

end

end awesome_exams.ma101a.final.y2024_fall.p6
