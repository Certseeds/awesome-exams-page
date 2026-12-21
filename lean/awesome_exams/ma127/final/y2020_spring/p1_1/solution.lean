module

public import awesome_exams.ma127.final.y2020_spring.p1_1.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p1_1

public section

private lemma exists_unit_circle_angle {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ 2 * Real.pi ∧ Real.cos φ = a ∧ Real.sin φ = b := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
  have ha_bounds : -1 ≤ a ∧ a ≤ 1 := abs_le.mp ((sq_le_one_iff_abs_le_one a).mp ha2)
  have hsin_arccos_eq : Real.sin (Real.arccos a) = |b| := by
    rw [Real.sin_arccos]
    have h1 : 1 - a ^ 2 = b ^ 2 := by linarith [hab]
    rw [h1, Real.sqrt_sq_eq_abs]
  by_cases hb0 : 0 ≤ b
  · refine ⟨Real.arccos a, Real.arccos_nonneg a, ?_,
      Real.cos_arccos ha_bounds.1 ha_bounds.2, ?_⟩
    · have hle := Real.arccos_le_pi a
      linarith [Real.pi_pos]
    · rw [hsin_arccos_eq, abs_of_nonneg hb0]
  · have hbneg : b < 0 := lt_of_not_ge hb0
    refine ⟨2 * Real.pi - Real.arccos a, ?_, ?_, ?_, ?_⟩
    · have hle := Real.arccos_le_pi a
      linarith [Real.pi_pos]
    · have hge := Real.arccos_nonneg a
      linarith [Real.pi_pos]
    · rw [Real.cos_two_pi_sub, Real.cos_arccos ha_bounds.1 ha_bounds.2]
    · rw [Real.sin_two_pi_sub, hsin_arccos_eq, abs_of_neg hbneg]
      ring

private lemma circle_equation_forward (θ : ℝ) :
    (2 * Real.sin θ * Real.cos θ) ^ 2 +
        (2 * Real.sin θ * Real.sin θ - 1) ^ 2 = 1 := by
  have hs := Real.sin_sq_add_cos_sq θ
  have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  calc
    (2 * Real.sin θ * Real.cos θ) ^ 2 +
        (2 * Real.sin θ * Real.sin θ - 1) ^ 2
        = 4 * Real.sin θ ^ 2 * Real.cos θ ^ 2 +
            4 * Real.sin θ ^ 4 - 4 * Real.sin θ ^ 2 + 1 := by ring
    _ = 4 * Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) +
            4 * Real.sin θ ^ 4 - 4 * Real.sin θ ^ 2 + 1 := by rw [hc]
    _ = 1 := by ring

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt
  ext p
  constructor
  · rintro ⟨θ, _hθ, hp⟩
    rw [hp]
    unfold circle1_1 polarPoint1_1
    simp only [Set.mem_ofPred_eq]
    exact circle_equation_forward θ
  · intro hp
    have hp' : p.1 ^ 2 + (p.2 - 1) ^ 2 = 1 := hp
    have hab : (1 - p.2) ^ 2 + p.1 ^ 2 = 1 := by
      have h : (1 - p.2) ^ 2 = (p.2 - 1) ^ 2 := by ring
      linarith [hp']
    obtain ⟨φ, hφ0, hφ2π, hcosφ, hsinφ⟩ :=
      exists_unit_circle_angle (a := 1 - p.2) (b := p.1) hab
    let θ : ℝ := φ / 2
    have h2θ : 2 * θ = φ := by
      dsimp only [θ]
      ring
    have hcos2 : Real.cos (2 * θ) = 1 - p.2 := by
      rw [h2θ, hcosφ]
    have hsin2 : Real.sin (2 * θ) = p.1 := by
      rw [h2θ, hsinφ]
    have hx : p.1 = 2 * Real.sin θ * Real.cos θ := by
      rw [← hsin2, Real.sin_two_mul]
    have hy : p.2 = 2 * Real.sin θ ^ 2 := by
      have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith [hcos2, hc2, hsc]
    refine ⟨θ, ?_, ?_⟩
    · constructor
      · dsimp only [θ]
        linarith [hφ0]
      · dsimp only [θ]
        linarith [hφ2π, Real.pi_pos]
    · unfold polarPoint1_1
      ext
      · exact hx
      · rw [hy]
        ring

end

end awesome_exams.ma127.final.y2020_spring.p1_1
