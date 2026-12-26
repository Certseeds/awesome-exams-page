module

public import awesome_exams.ma102a.midterm.y2024_spring.p2.statement

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p2

public section

open scoped Topology
open Filter

private lemma tendsto_max_abs_nhds_zero :
    Filter.Tendsto (fun p : ℝ × ℝ => max |p.1| |p.2|)
      (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ)) := by
  have h : Continuous (fun p : ℝ × ℝ => max |p.1| |p.2|) := by fun_prop
  have h0 := h.tendsto (0 : ℝ × ℝ)
  simpa using h0

theorem p2_exists : p2_exists_stmt := by
  intro α hα
  have hexp : (0 : ℝ) ≤ α - 1 := by linarith
  have hrpow : Filter.Tendsto (fun x : ℝ => x ^ (α - 1)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := (Real.continuousAt_rpow_const 0 (α - 1) (Or.inr hexp)).tendsto
    rwa [Real.zero_rpow (by linarith : α - 1 ≠ 0)] at h
  have hm : Filter.Tendsto (fun p : ℝ × ℝ => (max |p.1| |p.2|) ^ (α - 1))
      (𝓝[≠] (0 : ℝ × ℝ)) (𝓝 (0 : ℝ)) :=
    (hrpow.comp tendsto_max_abs_nhds_zero).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm (fun p => ?_) hm
  have hmpos : (0 : ℝ) ≤ max |p.1| |p.2| := le_max_of_le_left (abs_nonneg p.1)
  have hrnonneg : 0 ≤ (max |p.1| |p.2|) ^ (α - 1) := Real.rpow_nonneg hmpos _
  rw [Real.norm_eq_abs, limExpr, abs_mul, abs_of_nonneg hrnonneg]
  calc (max |p.1| |p.2|) ^ (α - 1) * |Real.sin (1 / (p.1 ^ 2 + p.2 ^ 2))|
      ≤ (max |p.1| |p.2|) ^ (α - 1) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hrnonneg
    _ = (max |p.1| |p.2|) ^ (α - 1) := mul_one _

private lemma limExpr_axis (α r : ℝ) (hr : 0 < r) :
    limExpr α (Real.sqrt r, (0 : ℝ)) =
      (Real.sqrt r) ^ (α - 1) * Real.sin (1 / r) := by
  unfold limExpr
  simp only [abs_of_nonneg (Real.sqrt_nonneg r), abs_zero,
    max_eq_left (Real.sqrt_nonneg r), zero_pow (two_ne_zero : (2 : ℕ) ≠ 0),
    Real.sq_sqrt (le_of_lt hr), add_zero]

private lemma axis_tendsto_nhdsWithin {r : ℕ → ℝ} (hr : ∀ n : ℕ, 0 < r n)
    (hr0 : Filter.Tendsto r Filter.atTop (𝓝 (0 : ℝ))) :
    Filter.Tendsto (fun n : ℕ => (Real.sqrt (r n), (0 : ℝ))) Filter.atTop
      (𝓝[≠] (0 : ℝ × ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Filter.Eventually.of_forall (fun n h => ?_)⟩
  · have hsq : Filter.Tendsto (fun n : ℕ => Real.sqrt (r n)) Filter.atTop (𝓝 (0 : ℝ)) := by
      have h := hr0.sqrt
      rwa [Real.sqrt_zero] at h
    have hp : Filter.Tendsto (fun n : ℕ => (Real.sqrt (r n), (0 : ℝ))) Filter.atTop
        (𝓝 ((0 : ℝ), (0 : ℝ))) := hsq.prodMk_nhds tendsto_const_nhds
    exact hp
  · have h1 : Real.sqrt (r n) = 0 := congrArg Prod.fst h
    have hpos : 0 < Real.sqrt (r n) := Real.sqrt_pos.mpr (hr n)
    linarith

theorem p2_not_exists : p2_not_exists_stmt := by
  intro α hα h
  obtain ⟨L, hL⟩ := h
  have hrpos : ∀ n : ℕ, 0 < (((n : ℝ) + 1) * Real.pi)⁻¹ := by
    intro n
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact inv_pos.mpr (mul_pos h1 Real.pi_pos)
  have hden : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.pi)
      Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right Filter.atTop 1
      tendsto_natCast_atTop_atTop).atTop_mul_const Real.pi_pos
  have hr0 : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1) * Real.pi)⁻¹)
      Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hden
  have hY : Filter.Tendsto
      (fun n : ℕ => (Real.sqrt ((((n : ℝ) + 1) * Real.pi)⁻¹), (0 : ℝ)))
      Filter.atTop (𝓝[≠] (0 : ℝ × ℝ)) :=
    axis_tendsto_nhdsWithin hrpos hr0
  have hvalY : ∀ n : ℕ,
      limExpr α (Real.sqrt ((((n : ℝ) + 1) * Real.pi)⁻¹), (0 : ℝ)) = 0 := by
    intro n
    rw [limExpr_axis α _ (hrpos n)]
    have harg : 1 / (((n : ℝ) + 1) * Real.pi)⁻¹ = ((n : ℝ) + 1) * Real.pi := by
      rw [one_div, inv_inv]
    have hsin : Real.sin (((n : ℝ) + 1) * Real.pi) = 0 := by
      simpa using Real.sin_nat_mul_pi (n + 1)
    rw [harg, hsin, mul_zero]
  have hLY : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 L) := by
    have hc := hL.comp hY
    simpa only [Function.comp_def, hvalY] using hc
  have hL0 : L = 0 := tendsto_nhds_unique hLY tendsto_const_nhds
  subst L
  have hupos : ∀ n : ℕ, 0 < (Real.pi / 2 + 2 * Real.pi * (n : ℝ))⁻¹ := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpi := Real.pi_pos
    apply inv_pos.mpr
    nlinarith
  have huden : Filter.Tendsto (fun n : ℕ => Real.pi / 2 + 2 * Real.pi * (n : ℝ))
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun n : ℕ => (2 * Real.pi) * (n : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop (R := ℝ))
    exact Filter.tendsto_atTop_add_const_left Filter.atTop (Real.pi / 2) h1
  have hu0 : Filter.Tendsto (fun n : ℕ => (Real.pi / 2 + 2 * Real.pi * (n : ℝ))⁻¹)
      Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp huden
  have hX : Filter.Tendsto
      (fun n : ℕ => (Real.sqrt ((Real.pi / 2 + 2 * Real.pi * (n : ℝ))⁻¹), (0 : ℝ)))
      Filter.atTop (𝓝[≠] (0 : ℝ × ℝ)) :=
    axis_tendsto_nhdsWithin hupos hu0
  have hvalX : ∀ n : ℕ,
      limExpr α (Real.sqrt ((Real.pi / 2 + 2 * Real.pi * (n : ℝ))⁻¹), (0 : ℝ)) =
        (Real.sqrt ((Real.pi / 2 + 2 * Real.pi * (n : ℝ))⁻¹)) ^ (α - 1) := by
    intro n
    rw [limExpr_axis α _ (hupos n)]
    have harg : 1 / (Real.pi / 2 + 2 * Real.pi * (n : ℝ))⁻¹ =
        Real.pi / 2 + 2 * Real.pi * (n : ℝ) := by
      rw [one_div, inv_inv]
    have hsin : Real.sin (Real.pi / 2 + 2 * Real.pi * (n : ℝ)) = 1 := by
      rw [show Real.pi / 2 + 2 * Real.pi * (n : ℝ) =
        Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [harg, hsin, mul_one]
  have hLX := hL.comp hX
  simp only [Function.comp_def, hvalX] at hLX
  have hsqrt0 : Filter.Tendsto
      (fun n : ℕ => Real.sqrt ((Real.pi / 2 + 2 * Real.pi * (n : ℝ))⁻¹))
      Filter.atTop (𝓝 (0 : ℝ)) := by
    have h := hu0.sqrt
    rwa [Real.sqrt_zero] at h
  have hev_small : ∀ᶠ (n : ℕ) in Filter.atTop,
      Real.sqrt ((Real.pi / 2 + 2 * Real.pi * (n : ℝ))⁻¹) < 1 :=
    hsqrt0.eventually (Iio_mem_nhds one_pos)
  have hev_one : ∀ᶠ (n : ℕ) in Filter.atTop, (1 : ℝ) ≤
      (Real.sqrt ((Real.pi / 2 + 2 * Real.pi * (n : ℝ))⁻¹)) ^ (α - 1) := by
    filter_upwards [hev_small] with n hn
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (Real.sqrt_pos.mpr (hupos n)) (le_of_lt hn) (by linarith)
  have hev_close : ∀ᶠ (n : ℕ) in Filter.atTop,
      dist ((Real.sqrt ((Real.pi / 2 + 2 * Real.pi * (n : ℝ))⁻¹)) ^ (α - 1)) 0 < 1 / 2 :=
    (Metric.tendsto_nhds.mp hLX (1 / 2) (by norm_num))
  obtain ⟨n, h1, h2⟩ := (hev_one.and hev_close).exists
  rw [Real.dist_eq, sub_zero] at h2
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤
    (Real.sqrt ((Real.pi / 2 + 2 * Real.pi * (n : ℝ))⁻¹)) ^ (α - 1))] at h2
  linarith

set_option linter.dupNamespace false in
theorem p2 : p2_stmt := ⟨p2_exists, p2_not_exists⟩

end

end awesome_exams.ma102a.midterm.y2024_spring.p2
