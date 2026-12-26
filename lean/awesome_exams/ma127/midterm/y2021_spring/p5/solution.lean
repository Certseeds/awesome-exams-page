module

public import awesome_exams.ma127.midterm.y2021_spring.p5.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.OuterMeasure.Defs -- shake: keep
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p5

@[expose] public section

open Filter MeasureTheory
open scoped Topology Interval

private lemma f5_bound (p : ℝ × ℝ) : ‖f5 p‖ ≤ |p.2| := by
  unfold f5
  split_ifs with hp
  · simp
  · rw [Real.norm_eq_abs, abs_mul]
    calc |p.2| * |Real.sin (1 / (p.1 ^ 2 + p.2 ^ 2))|
        ≤ |p.2| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |p.2| := by ring

/-- 第 5-1 题。 -/
theorem p5_1 : p5_1_stmt := by
  unfold p5_1_stmt ContinuousAt
  have h0 : f5 (0, 0) = 0 := by simp [f5]
  rw [h0]
  have hbound : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), ‖f5 p‖ ≤ |p.2| :=
    Eventually.of_forall f5_bound
  have htend : Tendsto (fun p : ℝ × ℝ => |p.2|) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℝ)) := by
    have hcont : Continuous (fun p : ℝ × ℝ => |p.2|) := by fun_prop
    simpa using hcont.continuousAt (x := ((0 : ℝ), (0 : ℝ))).tendsto
  exact squeeze_zero_norm' hbound htend

private lemma slice_x_eq_zero (t : ℝ) : f5 (t, 0) = 0 := by
  unfold f5
  by_cases ht : t = 0
  · simp [ht]
  · simp [ht]

/-- 第 5-2 题。 -/
theorem p5_2 : p5_2_stmt := by
  have hzero : (fun t : ℝ => f5 (t, 0)) = fun _ : ℝ => (0 : ℝ) := by
    funext t
    exact slice_x_eq_zero t
  have hdiff : DifferentiableAt ℝ (fun t : ℝ => f5 (t, 0)) 0 := by
    rw [hzero]
    exact differentiableAt_const 0
  have hderiv : deriv (fun t : ℝ => f5 (t, 0)) 0 = 0 := by
    rw [hzero, deriv_const]
  refine ⟨hdiff, hderiv, ?_⟩
  -- y 切片不可微
  intro hd
  have hderiv_at : HasDerivAt (fun s : ℝ => f5 (0, s)) (deriv (fun s : ℝ => f5 (0, s)) 0) 0 :=
    hd.hasDerivAt
  have hslope := (hasDerivAt_iff_tendsto_slope_zero).mp hderiv_at
  -- 在去心邻域上斜率为 sin(1/s^2)
  have hslope_eq : (fun t : ℝ => t⁻¹ • (f5 (0, 0 + t) - f5 (0, 0))) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun t : ℝ => Real.sin (1 / t ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have hf : f5 (0, t) = t * Real.sin (1 / t ^ 2) := by
      unfold f5
      simp [ht0]
    have hf0 : f5 (0, 0) = 0 := by simp [f5]
    simp [hf, hf0, ht0, smul_eq_mul]
  have hsin_lim : Tendsto (fun t : ℝ => Real.sin (1 / t ^ 2)) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv (fun s : ℝ => f5 (0, s)) 0)) :=
    hslope.congr' hslope_eq
  -- 两个序列分别给出极限 1 和 0
  have hseq : ∀ (c : ℝ), 0 < c →
      Tendsto (fun n : ℕ => 1 / Real.sqrt (c + 2 * Real.pi * (n : ℝ))) atTop (𝓝[≠] (0 : ℝ)) := by
    intro c hc
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hlin : Tendsto (fun n : ℕ => c + 2 * Real.pi * (n : ℝ)) atTop atTop := by
        have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop (by positivity) h1
        exact Filter.tendsto_atTop_add_const_left atTop c h2
      have hsq : Tendsto (fun n : ℕ => Real.sqrt (c + 2 * Real.pi * (n : ℝ))) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp hlin
      have hinv : Tendsto (fun n : ℕ => (Real.sqrt (c + 2 * Real.pi * (n : ℝ)))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsq
      simpa [one_div] using hinv
    · filter_upwards with n
      have hpos : 0 < Real.sqrt (c + 2 * Real.pi * (n : ℝ)) := by
        apply Real.sqrt_pos.mpr
        positivity
      exact (one_div_ne_zero hpos.ne')
  -- sin 值
  let u : ℕ → ℝ := fun n => 1 / Real.sqrt (Real.pi / 2 + 2 * Real.pi * (n : ℝ))
  let v : ℕ → ℝ := fun n => 1 / Real.sqrt (Real.pi + 2 * Real.pi * (n : ℝ))
  have hu : Tendsto u atTop (𝓝[≠] (0 : ℝ)) := hseq (Real.pi / 2) (by positivity)
  have hv : Tendsto v atTop (𝓝[≠] (0 : ℝ)) := hseq Real.pi Real.pi_pos
  have hsin_u : ∀ n : ℕ, Real.sin (1 / (u n) ^ 2) = 1 := by
    intro n
    have hd : 0 < Real.pi / 2 + 2 * Real.pi * (n : ℝ) := by positivity
    have hu2 : 1 / (u n) ^ 2 = Real.pi / 2 + 2 * Real.pi * (n : ℝ) := by
      simp only [u, one_div]
      rw [inv_pow, inv_inv, Real.sq_sqrt hd.le]
    rw [hu2]
    have harg : Real.pi / 2 + 2 * Real.pi * (n : ℝ) = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin_v : ∀ n : ℕ, Real.sin (1 / (v n) ^ 2) = 0 := by
    intro n
    have hd : 0 < Real.pi + 2 * Real.pi * (n : ℝ) := by positivity
    have hv2 : 1 / (v n) ^ 2 = Real.pi + 2 * Real.pi * (n : ℝ) := by
      simp only [v, one_div]
      rw [inv_pow, inv_inv, Real.sq_sqrt hd.le]
    rw [hv2]
    have harg : Real.pi + 2 * Real.pi * (n : ℝ) = Real.pi + (n : ℝ) * (2 * Real.pi) := by
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
  have hLu : Tendsto (fun n : ℕ => Real.sin (1 / (u n) ^ 2)) atTop
      (𝓝 (deriv (fun s : ℝ => f5 (0, s)) 0)) := hsin_lim.comp hu
  have hLv : Tendsto (fun n : ℕ => Real.sin (1 / (v n) ^ 2)) atTop
      (𝓝 (deriv (fun s : ℝ => f5 (0, s)) 0)) := hsin_lim.comp hv
  have hconstu : Tendsto (fun n : ℕ => Real.sin (1 / (u n) ^ 2)) atTop (𝓝 (1 : ℝ)) := by
    have hfun : (fun n : ℕ => Real.sin (1 / (u n) ^ 2)) = fun _ : ℕ => (1 : ℝ) := funext hsin_u
    rw [hfun]
    exact tendsto_const_nhds
  have hconstv : Tendsto (fun n : ℕ => Real.sin (1 / (v n) ^ 2)) atTop (𝓝 (0 : ℝ)) := by
    have hfun : (fun n : ℕ => Real.sin (1 / (v n) ^ 2)) = fun _ : ℕ => (0 : ℝ) := funext hsin_v
    rw [hfun]
    exact tendsto_const_nhds
  have h1 : deriv (fun s : ℝ => f5 (0, s)) 0 = 1 := tendsto_nhds_unique hLu hconstu
  have h2 : deriv (fun s : ℝ => f5 (0, s)) 0 = 0 := tendsto_nhds_unique hLv hconstv
  rw [h1] at h2
  norm_num at h2

end

end awesome_exams.ma127.midterm.y2021_spring.p5
