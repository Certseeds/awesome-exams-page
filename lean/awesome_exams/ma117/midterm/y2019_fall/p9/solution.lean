module

public import awesome_exams.ma117.midterm.y2019_fall.p9.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p9

@[expose] public section

open MeasureTheory

private lemma deriv_F9 (x : ℝ) : deriv F9 x = 2 * x * Real.cos (2 * x ^ 4) := by
  have hf : Continuous (fun t : ℝ => Real.cos (2 * t ^ 2)) := by fun_prop
  have hint : IntervalIntegrable (fun t : ℝ => Real.cos (2 * t ^ 2)) volume (2019 : ℝ) (x ^ 2) :=
    hf.intervalIntegrable _ _
  have hG : HasDerivAt (fun u : ℝ => ∫ t in (2019 : ℝ)..u, Real.cos (2 * t ^ 2))
      (Real.cos (2 * (x ^ 2) ^ 2)) (x ^ 2) := by
    refine intervalIntegral.integral_hasDerivAt_right hint ?_ ?_
    · exact hf.stronglyMeasurableAtFilter volume (nhds (x ^ 2))
    · exact hf.continuousAt
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hcomp : HasDerivAt ((fun u : ℝ => ∫ t in (2019 : ℝ)..u, Real.cos (2 * t ^ 2)) ∘
      (fun x : ℝ => x ^ 2)) (Real.cos (2 * (x ^ 2) ^ 2) * (2 * x)) x :=
    hG.comp (h := fun z : ℝ => z ^ 2) x hsq
  have hfun : ((fun u : ℝ => ∫ t in (2019 : ℝ)..u, Real.cos (2 * t ^ 2)) ∘
      (fun x : ℝ => x ^ 2)) = F9 := rfl
  have hcomp' : HasDerivAt F9 (Real.cos (2 * (x ^ 2) ^ 2) * (2 * x)) x := by
    rw [← hfun]
    exact hcomp
  rw [hcomp'.deriv]
  have harg : 2 * (x ^ 2) ^ 2 = 2 * x ^ 4 := by ring
  rw [harg]
  ring

private lemma cos_eq_zero_iff_Icc_zero_two {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ ≤ 2) :
    Real.cos θ = 0 ↔ θ = Real.pi / 2 := by
  constructor
  · intro hcos
    rw [Real.cos_eq_zero_iff] at hcos
    rcases hcos with ⟨k, hk⟩
    have hpi := Real.pi_pos
    by_cases hkneg : k < 0
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have hle : θ ≤ -Real.pi / 2 := by
        rw [hk]
        nlinarith
      nlinarith
    · have hk_nonneg : (0 : ℤ) ≤ k := le_of_not_gt hkneg
      by_cases hkpos : 0 < k
      · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        have hgt : 2 < θ := by
          rw [hk]
          nlinarith [Real.pi_gt_three]
        nlinarith
      · have hk0 : k = 0 := by omega
        rw [hk, hk0]
        norm_num
  · intro hθ
    rw [hθ, Real.cos_pi_div_two]

theorem p9 : p9_stmt := by
  intro x hx
  have hx_low : -1 ≤ x := hx.1
  have hx_high : x ≤ 1 := hx.2
  have hx_sq : x ^ 2 ≤ 1 := by
    have hprod : 0 ≤ (1 - x) * (1 + x) := by
      exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hx4_low : 0 ≤ x ^ 4 := by positivity
  have hx4_high : x ^ 4 ≤ 1 := by
    nlinarith [sq_nonneg (x ^ 2), hx_sq]
  have hcosiff : Real.cos (2 * x ^ 4) = 0 ↔ x ^ 4 = Real.pi / 4 := by
    rw [cos_eq_zero_iff_Icc_zero_two (by nlinarith) (by nlinarith)]
    constructor <;> intro h <;> linarith
  rw [deriv_F9]
  constructor
  · intro hzero
    rw [mul_eq_zero] at hzero
    rcases hzero with h2x | hcos
    · left; linarith
    · right; exact hcosiff.mp hcos
  · intro h
    rw [mul_eq_zero]
    rcases h with rfl | h4
    · left; norm_num
    · right; exact hcosiff.mpr h4

end

end awesome_exams.ma117.midterm.y2019_fall.p9
