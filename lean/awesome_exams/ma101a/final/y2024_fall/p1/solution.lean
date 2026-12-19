module

public import awesome_exams.ma101a.final.y2024_fall.p1.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2024_fall.p1

open Filter
open scoped Topology BigOperators

public section

/-! ### 1-1：$\int \frac{dx}{e^x+e^{-x}}=\arctan(e^x)+C$ -/

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt
  intro x
  have h : HasDerivAt (fun y : ℝ => Real.arctan (Real.exp y))
      (1 / (1 + Real.exp x ^ 2) * Real.exp x) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arctan (Real.exp x)).comp x (Real.hasDerivAt_exp x)
  convert h using 1
  rw [Real.exp_neg, show Real.exp x ^ 2 = Real.exp x * Real.exp x by ring]
  have hne : Real.exp x ≠ 0 := Real.exp_ne_zero x
  field_simp [hne]
  ring

/-! ### 1-2：有理函数的不定积分 -/

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt
  intro x hx
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hx2 : x ^ 2 + 2 * x + 2 ≠ 0 := by nlinarith [sq_nonneg (x + 1)]
  have hinner1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
  have hA : HasDerivAt (fun y : ℝ => Real.log (y - 1)) ((x - 1)⁻¹) x := by
    simpa [one_div] using hinner1.log hx1
  have hB : HasDerivAt (fun y : ℝ => (y - 1)⁻¹) (-((x - 1) ^ 2)⁻¹) x := by
    have := hinner1.inv hx1
    convert this using 1
    ring
  have hpoly : HasDerivAt (fun y : ℝ => y ^ 2 + 2 * y + 2) (2 * x + 2) x := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have h3 : HasDerivAt (fun y : ℝ => (2 : ℝ)) 0 x := hasDerivAt_const x 2
    have h := (h1.add h2).add h3
    convert h using 1
    ring
  have hC : HasDerivAt (fun y : ℝ => Real.log (y ^ 2 + 2 * y + 2))
      ((2 * x + 2) / (x ^ 2 + 2 * x + 2)) x := by
    have := hpoly.log hx2
    convert this using 1
  have hC2 : HasDerivAt (fun y : ℝ => (1 / 2) * Real.log (y ^ 2 + 2 * y + 2))
      ((1 / 2) * ((2 * x + 2) / (x ^ 2 + 2 * x + 2))) x :=
    hC.const_mul (1 / 2)
  have hinner4 : HasDerivAt (fun y : ℝ => y + 1) 1 x := by
    simpa using (hasDerivAt_id x).add_const (1 : ℝ)
  have hD : HasDerivAt (fun y : ℝ => -Real.arctan (y + 1))
      (-(1 / (1 + (x + 1) ^ 2))) x := by
    have h := (Real.hasDerivAt_arctan (x + 1)).comp x hinner4
    have hn := h.neg
    convert hn using 1
    · funext y
      simp [Function.comp_def]
    · rw [mul_one]
  have hcomb := (((hA.sub hB).add hC2).add hD)
  convert hcomb using 1
  · funext y
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · have hx2a : 2 * (1 + x) + x ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x + 1)]
    field_simp [hx1, hx2, hx2a]
    ring_nf
    field_simp [hx2a]
    ring

/-! ### 1-3：$\int_0^2 (2-x)\sqrt{4x-x^2}\,dx=\frac83$ -/

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt
  let G : ℝ → ℝ := fun y => (1 / 3) * Real.rpow (4 * y - y ^ 2) (3 / 2 : ℝ)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt G ((2 - x) * Real.sqrt (4 * x - x ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    have hbase : HasDerivAt (fun y : ℝ => 4 * y - y ^ 2) (4 - 2 * x) x := by
      have h1 : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by
        simpa using (hasDerivAt_id x).const_mul 4
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h := h1.sub h2
      convert h using 1
    have hp : HasDerivAt (fun z : ℝ => z ^ (3 / 2 : ℝ))
        ((3 / 2 : ℝ) * (4 * x - x ^ 2) ^ ((3 / 2 : ℝ) - 1))
        (4 * x - x ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inr (by norm_num : (1 : ℝ) ≤ 3 / 2))
    have hcomp := HasDerivAt.comp (x := x)
      (h := fun y : ℝ => 4 * y - y ^ 2)
      (h₂ := fun z : ℝ => z ^ (3 / 2 : ℝ)) hp hbase
    have hG := hcomp.const_mul (1 / 3)
    have hG' : HasDerivAt G
        (1 / 3 * ((3 / 2 : ℝ) * (4 * x - x ^ 2) ^ ((3 / 2 : ℝ) - 1) * (4 - 2 * x))) x := by
      simpa [G, Function.comp_def] using hG
    convert hG' using 1
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    ring
  have hint : IntervalIntegrable (fun x : ℝ => (2 - x) * Real.sqrt (4 * x - x ^ 2))
      MeasureTheory.volume 0 2 := by
    apply Continuous.intervalIntegrable
    have h1 : Continuous (fun x : ℝ => (2 - x) * Real.sqrt (4 * x - x ^ 2)) := by
      refine Continuous.mul (continuous_const.sub continuous_id) ?_
      refine Real.continuous_sqrt.comp ?_
      exact (continuous_const.mul continuous_id).sub (continuous_id.pow 2)
    exact h1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC]
  have harg1 : 4 * (2 : ℝ) - (2 : ℝ) ^ 2 = 4 := by norm_num
  have harg0 : 4 * (0 : ℝ) - (0 : ℝ) ^ 2 = 0 := by norm_num
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    have hbase : (4 : ℝ) = (2 : ℝ) ^ ((2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_num
    rw [hbase, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num]
    rw [Real.rpow_natCast]
    norm_num
  have h0 : (0 : ℝ) ^ (3 / 2 : ℝ) = 0 := by
    apply Real.zero_rpow
    norm_num
  change (1 / 3) * (4 * (2 : ℝ) - (2 : ℝ) ^ 2) ^ (3 / 2 : ℝ) -
    (1 / 3) * (4 * (0 : ℝ) - (0 : ℝ) ^ 2) ^ (3 / 2 : ℝ) = 8 / 3
  rw [harg1, harg0, h4, h0]
  norm_num

/-! ### 1-4：$\lim_{x\to+\infty}\frac{(1+1/x+2/x^2)^{x^2}}{e^x}=e^{3/2}$ -/

/-- 对数在 $0$ 处的二阶 Taylor 估计：对 $|u|<1$，
$|\log(1+u)-(u-u^2/2)|\le |u|^3/(1-|u|)$。 -/
private lemma log_one_add_bound (u : ℝ) (hu : |u| < 1) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ |u| ^ 3 / (1 - |u|) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by simpa using hu) 2
  have hsum : (∑ i ∈ Finset.range 2, (-u) ^ (i + 1) / ((i : ℝ) + 1))
      = -u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
    ring
  rw [hsum] at h
  simp only [sub_neg_eq_add] at h
  have heq : -u + u ^ 2 / 2 + Real.log (1 + u) =
      Real.log (1 + u) - (u - u ^ 2 / 2) := by ring
  rw [heq] at h
  simpa [abs_neg] using h

/-- 当 $t>0$ 且 $t<1/4$ 时，
$\left|\frac{\log(1+t+2t^2)-t}{t^2}-\frac32\right|\le 30t$。 -/
private lemma quadratic_log_estimate (t : ℝ) (ht : 0 < t) (ht4 : t < 1 / 4) :
    |(Real.log (1 + t + 2 * t ^ 2) - t) / t ^ 2 - 3 / 2| ≤ 30 * t := by
  let u : ℝ := t + 2 * t ^ 2
  have hu_pos : 0 < u := by dsimp [u]; nlinarith [sq_nonneg t]
  have hu_lt : u < 1 := by dsimp [u]; nlinarith [sq_nonneg t, ht4]
  have habs_u : |u| < 1 := by rwa [abs_of_pos hu_pos]
  have hR := log_one_add_bound u habs_u
  let R : ℝ := Real.log (1 + u) - (u - u ^ 2 / 2)
  have hR_abs : |R| ≤ u ^ 3 / (1 - u) := by
    dsimp [R]
    rw [abs_of_pos hu_pos] at hR
    exact hR
  have hquad : 0 < t * (1 - 4 * t) := mul_pos ht (by linarith)
  have hu_le : u ≤ (3 / 2) * t := by dsimp [u]; nlinarith
  have hden_ge : (5 / 8 : ℝ) ≤ 1 - u := by linarith [hu_le, ht4]
  have hR_le : |R| ≤ (27 / 5) * t ^ 3 := by
    calc
      |R| ≤ u ^ 3 / (1 - u) := hR_abs
      _ ≤ ((3 / 2) * t) ^ 3 / (5 / 8) := by
        have hstep1 : u ^ 3 / (1 - u) ≤ u ^ 3 / (5 / 8) :=
          div_le_div_of_nonneg_left (pow_nonneg hu_pos.le 3) (by norm_num) hden_ge
        have hstep2 : u ^ 3 / (5 / 8) ≤ ((3 / 2) * t) ^ 3 / (5 / 8) :=
          (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 5 / 8)).mpr
            (pow_le_pow_left₀ hu_pos.le hu_le 3)
        exact hstep1.trans hstep2
      _ = (27 / 5) * t ^ 3 := by ring
  have hR_div : |R| / t ^ 2 ≤ (27 / 5) * t := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < t ^ 2)]
    calc
      |R| ≤ (27 / 5) * t ^ 3 := hR_le
      _ = (27 / 5) * t * t ^ 2 := by ring
  have hdiff_eq : (Real.log (1 + u) - t) / t ^ 2 - 3 / 2 =
      (-2 * t - 2 * t ^ 2) + R / t ^ 2 := by
    dsimp [R, u]
    have htne : t ≠ 0 := ne_of_gt ht
    field_simp [htne]
    ring
  have hbound : |(Real.log (1 + u) - t) / t ^ 2 - 3 / 2| ≤ 30 * t := by
    rw [hdiff_eq]
    have htri := abs_add_le (-2 * t - 2 * t ^ 2) (R / t ^ 2)
    have hRabs_eq : |R / t ^ 2| = |R| / t ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
    have hpoly_abs : |-2 * t - 2 * t ^ 2| ≤ 2 * t + 2 * t ^ 2 := by
      have h1 : |-2 * t| = 2 * t := by rw [abs_mul, abs_neg, abs_of_pos ht]; norm_num
      have h2 : |2 * t ^ 2| = 2 * t ^ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos ht 2)]
      calc |-2 * t - 2 * t ^ 2| = |-2 * t + -(2 * t ^ 2)| := by ring_nf
        _ ≤ |-2 * t| + |-(2 * t ^ 2)| := abs_add_le _ _
        _ = 2 * t + 2 * t ^ 2 := by rw [h1, abs_neg, h2]
    calc
      |(-2 * t - 2 * t ^ 2) + R / t ^ 2|
          ≤ |-2 * t - 2 * t ^ 2| + |R / t ^ 2| := htri
      _ ≤ (2 * t + 2 * t ^ 2) + (27 / 5) * t := by
            rw [hRabs_eq]
            linarith [hpoly_abs, hR_div]
      _ ≤ 30 * t := by
            have ht2_le_t : t ^ 2 ≤ t := by nlinarith [ht, ht4]
            nlinarith [ht2_le_t, ht]
  simpa [u, add_assoc] using hbound

/-- $\lim_{t\to0^+}\frac{\log(1+t+2t^2)-t}{t^2}=\frac32$。 -/
private lemma tendsto_quadratic_log :
    Tendsto (fun t : ℝ => (Real.log (1 + t + 2 * t ^ 2) - t) / t ^ 2)
      (𝓝[>] 0) (𝓝 (3 / 2)) := by
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |(Real.log (1 + t + 2 * t ^ 2) - t) / t ^ 2 - 3 / 2| ≤ 30 * t := by
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 / 4 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [self_mem_nhdsWithin, hlt] with t htpos ht4
    exact quadratic_log_estimate t htpos ht4
  have ht_tendsto : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlow : Tendsto (fun t : ℝ => (3 / 2 : ℝ) - 30 * t) (𝓝[>] 0) (𝓝 (3 / 2)) := by
    have h := (tendsto_const_nhds (x := (3 / 2 : ℝ))).sub (ht_tendsto.const_mul 30)
    simpa using h
  have hhigh : Tendsto (fun t : ℝ => (3 / 2 : ℝ) + 30 * t) (𝓝[>] 0) (𝓝 (3 / 2)) := by
    have h := (tendsto_const_nhds (x := (3 / 2 : ℝ))).add (ht_tendsto.const_mul 30)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hevent] with t ht
    have h := (abs_le.mp ht).1
    linarith
  · filter_upwards [hevent] with t ht
    have h := (abs_le.mp ht).2
    linarith

theorem p1_4 : p1_4_stmt := by
  unfold p1_4_stmt
  have ht : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact inv_pos.mpr hx
  have hcomp := tendsto_quadratic_log.comp ht
  have hcomp' : Tendsto
      (fun x : ℝ => (Real.log (1 + 1 / x + 2 / x ^ 2) - 1 / x) / (1 / x) ^ 2)
      atTop (𝓝 (3 / 2)) := by
    simpa [Function.comp_def, div_eq_mul_inv, one_div] using hcomp
  have heq : (fun x : ℝ => (Real.log (1 + 1 / x + 2 / x ^ 2) - 1 / x) / (1 / x) ^ 2)
      =ᶠ[atTop] (fun x : ℝ => x ^ 2 * Real.log (1 + 1 / x + 2 / x ^ 2) - x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxne : x ≠ 0 := hx.ne'
    field_simp [hxne]
  have hlog : Tendsto
      (fun x : ℝ => x ^ 2 * Real.log (1 + 1 / x + 2 / x ^ 2) - x)
      atTop (𝓝 (3 / 2)) := hcomp'.congr' heq
  have heq_rpow :
      (fun x : ℝ => Real.rpow (1 + 1 / x + 2 / x ^ 2) (x ^ 2) / Real.exp x)
        =ᶠ[atTop]
      (fun x : ℝ => Real.exp (x ^ 2 * Real.log (1 + 1 / x + 2 / x ^ 2) - x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hb : 0 < 1 + 1 / x + 2 / x ^ 2 := by
      have h1 : 0 < 1 / x := one_div_pos.mpr hx
      have h2 : 0 < 2 / x ^ 2 := by positivity
      positivity
    have hrw : Real.rpow (1 + 1 / x + 2 / x ^ 2) (x ^ 2) =
        Real.exp (Real.log (1 + 1 / x + 2 / x ^ 2) * x ^ 2) :=
      Real.rpow_def_of_pos hb (x ^ 2)
    rw [hrw, ← Real.exp_sub]
    congr 1
    ring
  have hexp_lim : Tendsto
      (fun x : ℝ => Real.exp (x ^ 2 * Real.log (1 + 1 / x + 2 / x ^ 2) - x))
      atTop (𝓝 (Real.exp (3 / 2))) := by
    have h := (Real.continuous_exp.tendsto (3 / 2 : ℝ)).comp hlog
    simpa [Function.comp_def] using h
  exact hexp_lim.congr' heq_rpow.symm

/-! ### 1-5：$\lim_{n\to\infty}\frac1n\sum_{k=1}^n e^{k/n}=e-1$ -/

/-- 把 `Icc 1 m` 上的求和改写为 `range m` 上的求和（指标从 `1` 开始）。 -/
private lemma sum_Icc_eq_sum_range (g : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, g k) = ∑ i ∈ Finset.range m, g (1 + i) := by
  rw [← Finset.Ico_succ_right_eq_Icc (a := 1) (b := m)]
  rw [Finset.sum_Ico_eq_sum_range]
  simp

theorem p1_5 : p1_5_stmt := by
  unfold p1_5_stmt
  have hinv0 : Tendsto (fun n : ℕ => (1 / (n : ℝ))) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hinvNE : ∀ᶠ n : ℕ in atTop, (1 / (n : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact one_div_ne_zero hnne
  have hinv_nhdsNE : Tendsto (fun n : ℕ => (1 / (n : ℝ))) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hinv0, hinvNE⟩
  have hslope : Tendsto (fun t : ℝ => (Real.exp t - 1) / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    have h' : Tendsto (fun t : ℝ => (Real.exp t - 1) / t)
        (𝓝[≠] (0 : ℝ)) (𝓝 (Real.exp 0)) := by
      refine h.congr ?_
      intro t
      simp [Real.exp_zero, smul_eq_mul, div_eq_mul_inv]
      ring
    simpa [Real.exp_zero] using h'
  have hratio : Tendsto
      (fun n : ℕ => (Real.exp (1 / (n : ℝ)) - 1) / (1 / (n : ℝ))) atTop (𝓝 1) :=
    hslope.comp hinv_nhdsNE
  have hrec_inv : Tendsto
      (fun n : ℕ => ((Real.exp (1 / (n : ℝ)) - 1) / (1 / (n : ℝ)))⁻¹)
      atTop (𝓝 1) := by
    simpa using hratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hrec : Tendsto
      (fun n : ℕ => (1 / (n : ℝ)) / (Real.exp (1 / (n : ℝ)) - 1))
      atTop (𝓝 1) := by
    refine hrec_inv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [inv_div]
  have hexp : Tendsto (fun n : ℕ => Real.exp (1 / (n : ℝ))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto (0 : ℝ)).comp hinv0
    simpa [Function.comp_def] using h
  have hprod : Tendsto
      (fun n : ℕ => (Real.exp 1 - 1) * Real.exp (1 / (n : ℝ)) *
        ((1 / (n : ℝ)) / (Real.exp (1 / (n : ℝ)) - 1)))
      atTop (𝓝 (Real.exp 1 - 1)) := by
    have hconst : Tendsto (fun _ : ℕ => (Real.exp 1 - 1)) atTop (𝓝 (Real.exp 1 - 1)) :=
      tendsto_const_nhds
    have h := (hconst.mul hexp).mul hrec
    simpa using h
  have heq : (fun n : ℕ =>
        (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, Real.exp ((k : ℝ) / (n : ℝ)))
      =ᶠ[atTop]
      (fun n : ℕ => (Real.exp 1 - 1) * Real.exp (1 / (n : ℝ)) *
        ((1 / (n : ℝ)) / (Real.exp (1 / (n : ℝ)) - 1))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let r : ℝ := Real.exp (1 / (n : ℝ))
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h1n : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero hnne
    have hr_ne_one : r ≠ 1 := by
      dsimp [r]
      intro h
      exact h1n ((Real.exp_eq_one_iff _).mp h)
    have hsum_eq : (∑ k ∈ Finset.Icc 1 n, Real.exp ((k : ℝ) / (n : ℝ)))
        = ∑ k ∈ Finset.Icc 1 n, r ^ k := by
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [r]
      rw [show (k : ℝ) / (n : ℝ) = (k : ℝ) * (1 / (n : ℝ)) by field_simp]
      rw [Real.exp_nat_mul]
    have hsum_geom : (∑ k ∈ Finset.Icc 1 n, r ^ k)
        = r * ((r ^ n - 1) / (r - 1)) := by
      rw [sum_Icc_eq_sum_range (fun k => r ^ k) n]
      have hrange : (∑ i ∈ Finset.range n, r ^ (1 + i)) =
          r * ∑ i ∈ Finset.range n, r ^ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [pow_add, pow_one]
      rw [hrange, geom_sum_eq hr_ne_one]
    have hrn : r ^ n = Real.exp 1 := by
      dsimp [r]
      rw [← Real.exp_nat_mul (1 / (n : ℝ)) n]
      congr 1
      field_simp [hnne]
    rw [hsum_eq, hsum_geom, hrn]
    change (1 / (n : ℝ)) * (r * ((Real.exp 1 - 1) / (r - 1))) =
      (Real.exp 1 - 1) * r * ((1 / (n : ℝ)) / (r - 1))
    ring
  exact hprod.congr' heq.symm

/-! ### 1-6：两个三角有理函数的定积分 -/

theorem p1_6 : p1_6_stmt := by
  unfold p1_6_stmt
  constructor
  · let H1 : ℝ → ℝ := fun y => (1 / 3) * ((Real.cos y)⁻¹) ^ 3 - (Real.cos y)⁻¹
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
        HasDerivAt H1 (Real.sin x ^ 3 / Real.cos x ^ 4) x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 4)] at hx
      have hcospos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1],
          by linarith [Real.pi_pos, hx.2]⟩
      have hcosne : Real.cos x ≠ 0 := ne_of_gt hcospos
      have hbase : HasDerivAt (fun z : ℝ => z⁻¹) (-(Real.cos x ^ 2)⁻¹) (Real.cos x) :=
        hasDerivAt_inv hcosne
      have hginv : HasDerivAt (fun y : ℝ => (Real.cos y)⁻¹)
          (Real.sin x / Real.cos x ^ 2) x := by
        have hcomp := HasDerivAt.comp (x := x) (h := Real.cos)
          (h₂ := fun z : ℝ => z⁻¹) hbase (Real.hasDerivAt_cos x)
        convert hcomp using 1
        · funext y
          rfl
        · field_simp [hcosne]
      have hpow := hginv.pow 3
      have hH := (hpow.const_mul (1 / 3)).sub hginv
      have htrig : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
        have := Real.sin_sq_add_cos_sq x
        linarith
      have hsin3 : Real.sin x ^ 3 = Real.sin x * (1 - Real.cos x ^ 2) := by
        calc Real.sin x ^ 3 = Real.sin x * Real.sin x ^ 2 := by ring
          _ = Real.sin x * (1 - Real.cos x ^ 2) := by rw [htrig]
      convert hH using 1
      norm_num
      field_simp [hcosne]
      rw [hsin3]
    have hsin_cont : ContinuousOn (fun x : ℝ => Real.sin x ^ 3)
        (Set.Icc (0 : ℝ) (Real.pi / 4)) :=
      Real.continuous_sin.continuousOn.pow 3
    have hcos_cont : ContinuousOn (fun x : ℝ => Real.cos x ^ 4)
        (Set.Icc (0 : ℝ) (Real.pi / 4)) :=
      Real.continuous_cos.continuousOn.pow 4
    have hcont : ContinuousOn (fun x : ℝ => Real.sin x ^ 3 / Real.cos x ^ 4)
        (Set.Icc (0 : ℝ) (Real.pi / 4)) := by
      apply ContinuousOn.div hsin_cont hcos_cont
      intro x hx
      have hcospos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1],
          by linarith [Real.pi_pos, hx.2]⟩
      exact ne_of_gt (pow_pos hcospos 4)
    have hint : IntervalIntegrable (fun x : ℝ => Real.sin x ^ 3 / Real.cos x ^ 4)
        MeasureTheory.volume 0 (Real.pi / 4) :=
      hcont.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hFTC]
    have hsqrtpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hcosinv : (Real.sqrt 2 / 2)⁻¹ = Real.sqrt 2 := by
      rw [inv_div]
      rw [div_eq_iff (ne_of_gt hsqrtpos)]
      rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
      calc (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [H1]
    change (1 / 3) * ((Real.cos (Real.pi / 4))⁻¹) ^ 3 -
        (Real.cos (Real.pi / 4))⁻¹ -
      ((1 / 3) * ((Real.cos 0)⁻¹) ^ 3 - (Real.cos 0)⁻¹) = (2 - Real.sqrt 2) / 3
    rw [Real.cos_pi_div_four, Real.cos_zero, hcosinv, hsq]
    norm_num
    ring
  · let H2 : ℝ → ℝ := fun y => (1 / 5) * Real.tan y ^ 5
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
        HasDerivAt H2 (Real.sin x ^ 4 / Real.cos x ^ 6) x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 4)] at hx
      have hcospos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1],
          by linarith [Real.pi_pos, hx.2]⟩
      have hcosne : Real.cos x ≠ 0 := ne_of_gt hcospos
      have htan := Real.hasDerivAt_tan hcosne
      have hpow := htan.pow 5
      have hH := hpow.const_mul (1 / 5)
      have hH' : HasDerivAt H2
          ((1 / 5) * (↑5 * Real.tan x ^ (5 - 1) * (1 / Real.cos x ^ 2))) x := by
        simpa [H2] using hH
      convert hH' using 1
      rw [Real.tan_eq_sin_div_cos]
      norm_num
      field_simp [hcosne]
    have hsin_cont : ContinuousOn (fun x : ℝ => Real.sin x ^ 4)
        (Set.Icc (0 : ℝ) (Real.pi / 4)) :=
      Real.continuous_sin.continuousOn.pow 4
    have hcos_cont : ContinuousOn (fun x : ℝ => Real.cos x ^ 6)
        (Set.Icc (0 : ℝ) (Real.pi / 4)) :=
      Real.continuous_cos.continuousOn.pow 6
    have hcont : ContinuousOn (fun x : ℝ => Real.sin x ^ 4 / Real.cos x ^ 6)
        (Set.Icc (0 : ℝ) (Real.pi / 4)) := by
      apply ContinuousOn.div hsin_cont hcos_cont
      intro x hx
      have hcospos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1],
          by linarith [Real.pi_pos, hx.2]⟩
      exact ne_of_gt (pow_pos hcospos 6)
    have hint : IntervalIntegrable (fun x : ℝ => Real.sin x ^ 4 / Real.cos x ^ 6)
        MeasureTheory.volume 0 (Real.pi / 4) :=
      hcont.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hFTC]
    dsimp [H2]
    rw [Real.tan_pi_div_four, Real.tan_zero]
    norm_num

/-- 第 1 题：六个小题的结论同时成立。 -/
theorem p1 : p1_stmt := ⟨p1_1, p1_2, p1_3, p1_4, p1_5, p1_6⟩

end

end awesome_exams.ma101a.final.y2024_fall.p1
