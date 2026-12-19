module

public import awesome_exams.ma101a.final.y2023_fall.p4.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2023_fall.p4

public section

/-! # 第 4 题解答：面积函数的最大值 -/

lemma p4_proof :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi → area θ ≤ 3 * Real.sqrt 3 / 4) ∧
      area (2 * Real.pi / 3) = 3 * Real.sqrt 3 / 4 := by
  constructor
  · intro θ h0 hpi
    have hs_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
    have hc_le_one : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have h1mc : 0 ≤ 1 - Real.cos θ := by linarith
    have hA_nonneg : 0 ≤ area θ := mul_nonneg hs_nonneg h1mc
    have hM_nonneg : 0 ≤ 3 * Real.sqrt 3 / 4 := by
      have hsq3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      positivity
    have hM2 : (3 * Real.sqrt 3 / 4) ^ 2 = 27 / 16 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hsq : (area θ) ^ 2 ≤ (3 * Real.sqrt 3 / 4) ^ 2 := by
      rw [hM2]
      set c : ℝ := Real.cos θ
      have hsin2 : (Real.sin θ) ^ 2 = 1 - c ^ 2 := by
        have h := Real.sin_sq_add_cos_sq θ
        have hc : c = Real.cos θ := rfl
        rw [hc]
        linarith
      have hid : 27 / 16 - (1 - c ^ 2) * (1 - c) ^ 2 =
          (1 / 16) * (2 * c + 1) ^ 2 * ((2 * c - 3) ^ 2 + 2) := by
        ring
      have hterm : 0 ≤ (1 / 16) * (2 * c + 1) ^ 2 * ((2 * c - 3) ^ 2 + 2) := by
        have h1 : 0 ≤ (2 * c + 1) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (2 * c - 3) ^ 2 + 2 := by nlinarith [sq_nonneg (2 * c - 3)]
        positivity
      have hupper : (1 - c ^ 2) * (1 - c) ^ 2 ≤ 27 / 16 := by
        nlinarith [hid, hterm]
      calc
        (area θ) ^ 2 = (Real.sin θ) ^ 2 * (1 - c) ^ 2 := by
          unfold area
          ring
        _ = (1 - c ^ 2) * (1 - c) ^ 2 := by rw [hsin2]
        _ ≤ 27 / 16 := hupper
    have habs := (sq_le_sq).mp hsq
    rw [abs_of_nonneg hA_nonneg, abs_of_nonneg hM_nonneg] at habs
    exact habs
  · unfold area
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    rw [hsin, hcos]
    ring

theorem p4 : p4_stmt := p4_proof

end

end awesome_exams.ma101a.final.y2023_fall.p4
