module

public import awesome_exams.ma101a.midterm.y2022_fall.p3.statement
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2022_fall.p3

open Filter
open scoped Topology

public section

/-- 对 `x > 0` 与 `n ≠ 0`，有 `(1 / x^n)^(1/n) = 1 / x`。 -/
private lemma one_div_pow_rpow {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) :
    Real.rpow (1 / x ^ n) (1 / (n : ℝ)) = 1 / x := by
  have h : Real.rpow ((1 / x) ^ n) ((n : ℝ)⁻¹) = 1 / x :=
    Real.pow_rpow_inv_natCast (by positivity) hn
  simpa [one_div, one_div_pow] using h

/-- 对 `x > 0` 与 `n ≠ 0`，有 `(2 / x^n)^(1/n) = 2^(1/n) * (1 / x)`。 -/
private lemma two_div_pow_rpow {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) :
    Real.rpow (2 / x ^ n) (1 / (n : ℝ)) =
      Real.rpow (2 : ℝ) (1 / (n : ℝ)) * (1 / x) := by
  have hsplit : (2 : ℝ) / x ^ n = 2 * (1 / x ^ n) := by ring
  rw [hsplit]
  change ((2 : ℝ) * (1 / x ^ n)) ^ (1 / (n : ℝ)) =
    (2 : ℝ) ^ (1 / (n : ℝ)) * (1 / x)
  rw [Real.mul_rpow (by norm_num) (by positivity : (0 : ℝ) ≤ 1 / x ^ n)]
  change Real.rpow (2 : ℝ) (1 / (n : ℝ)) * Real.rpow (1 / x ^ n) (1 / (n : ℝ)) =
    Real.rpow (2 : ℝ) (1 / (n : ℝ)) * (1 / x)
  rw [one_div_pow_rpow hx hn]

/-- 若 `0 < x ≤ y`，则 `(1/x^n + 1/y^n)^(1/n) → 1/x`（`n → ∞`）。 -/
private lemma tendsto_rpow_add_inv (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    Tendsto (fun n : ℕ => Real.rpow (1 / x ^ n + 1 / y ^ n) (1 / (n : ℝ)))
      atTop (𝓝 (1 / x)) := by
  -- `2^(1/n) → 1`，由 `2^t` 在 `t = 0` 处的连续性与 `1/n → 0` 得到
  have h2 : Tendsto (fun n : ℕ => Real.rpow (2 : ℝ) (1 / (n : ℝ))) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ => Real.rpow (2 : ℝ) t) 0 :=
      Real.continuousAt_const_rpow (a := 2) (b := 0)
    have h := hcont.tendsto.comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Function.comp_def, one_div, Real.rpow_zero] using h
  -- 上界 `(2 / x^n)^(1/n)`，最终等于 `2^(1/n) * (1/x)`
  have hupper : Tendsto (fun n : ℕ => Real.rpow (2 / x ^ n) (1 / (n : ℝ)))
      atTop (𝓝 (1 / x)) := by
    have hmul : Tendsto (fun n : ℕ => Real.rpow (2 : ℝ) (1 / (n : ℝ)) * (1 / x))
        atTop (𝓝 (1 / x)) := by
      simpa using h2.mul_const (1 / x)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (two_div_pow_rpow hx (by omega)).symm
  -- 下界 `(1 / x^n)^(1/n)`，最终等于 `1 / x`
  have hlower : Tendsto (fun n : ℕ => Real.rpow (1 / x ^ n) (1 / (n : ℝ)))
      atTop (𝓝 (1 / x)) := by
    have hconst : Tendsto (fun _ : ℕ => (1 / x : ℝ)) atTop (𝓝 (1 / x)) :=
      tendsto_const_nhds
    refine hconst.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (one_div_pow_rpow hx (by omega)).symm
  -- 夹逼：`(1/x^n)^(1/n) ≤ (1/x^n + 1/y^n)^(1/n) ≤ (2/x^n)^(1/n)`
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hyn : 0 < y ^ n := pow_pos hy n
    have hle : (1 / x ^ n) ≤ 1 / x ^ n + 1 / y ^ n := by
      linarith [one_div_pos.mpr hyn]
    exact Real.rpow_le_rpow (by positivity) hle (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hpow : x ^ n ≤ y ^ n := pow_le_pow_left₀ hx.le hxy n
    have hrecip : (1 / y ^ n) ≤ 1 / x ^ n :=
      one_div_le_one_div_of_le (pow_pos hx n) hpow
    have hsum : (1 / x ^ n + 1 / y ^ n) ≤ 2 / x ^ n := by
      have h2 : (1 / x ^ n) + (1 / x ^ n) = 2 / x ^ n := by ring
      linarith
    exact Real.rpow_le_rpow (by positivity) hsum (by positivity)

/-- 第 3 题：对任意正实数 `a > 0, b > 0`，有
`lim_{n→∞} (1/a^n + 1/b^n)^(1/n) = 1 / min a b`。 -/
theorem p3 : p3_stmt := by
  intro a b ha hb
  rcases le_total a b with h | h
  · simpa [min_eq_left h] using tendsto_rpow_add_inv a b ha hb h
  · simpa [min_eq_right h, add_comm] using tendsto_rpow_add_inv b a hb ha h

end

end awesome_exams.ma101a.midterm.y2022_fall.p3
