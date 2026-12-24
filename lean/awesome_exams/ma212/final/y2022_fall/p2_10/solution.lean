module

public import awesome_exams.ma212.final.y2022_fall.p2_10.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p2_10

open MeasureTheory ProbabilityTheory
open scoped Real

public section

private lemma uniformFamily_mean {θ : ℝ} (hθ : -2 < θ) :
    ∫ x : ℝ, x ∂uniformFamily θ = 2 * θ + 2 := by
  have hab : θ ≤ 3 * θ + 4 := by linarith
  have hpos : 0 < (3 * θ + 4) - θ := by linarith
  have hu : pdf.IsUniform id (Set.Icc θ (3 * θ + 4)) (uniformFamily θ) volume :=
    pdf.IsUniform.cond
  calc ∫ x : ℝ, x ∂uniformFamily θ
      = (volume (Set.Icc θ (3 * θ + 4)))⁻¹.toReal *
          ∫ x : ℝ in Set.Icc θ (3 * θ + 4), x := by
        simpa only [id_eq] using pdf.IsUniform.integral_eq hu
    _ = (2 * θ + 4)⁻¹ * ((3 * θ + 4) ^ 2 - θ ^ 2) / 2 := by
        rw [Real.volume_Icc, ENNReal.toReal_inv, ENNReal.toReal_ofReal (le_of_lt hpos)]
        have hint : ∫ x : ℝ in Set.Icc θ (3 * θ + 4), x =
            ((3 * θ + 4) ^ 2 - θ ^ 2) / 2 := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hab]
          exact integral_id
        rw [hint]
        have hsub : (3 * θ + 4) - θ = 2 * θ + 4 := by ring
        rw [hsub]
        ring
    _ = 2 * θ + 2 := by
        have hne : 2 * θ + 4 ≠ 0 := by linarith
        field_simp
        ring

theorem p2_10 : p2_10_stmt := by
  constructor
  · intro θ hθ
    exact uniformFamily_mean hθ
  · intro n hn X θ hθ
    rw [uniformFamily_mean hθ]
    constructor <;> intro h <;> linarith

end

end awesome_exams.ma212.final.y2022_fall.p2_10
