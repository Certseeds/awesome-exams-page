module

public import awesome_exams.ma117.midterm.y2024_fall.p1_5.statement
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p1_5

open Filter Topology

public section

theorem p1_5 : p1_5_stmt := by
  have hC : ∀ (f : ℝ → ℝ) (a : ℝ),
      HasDerivAt f 0 a → f a = 0 →
        HasDerivAt (fun x : ℝ => |f x|) 0 a := by
    intro f a hf hfa
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : Tendsto (fun t : ℝ => t⁻¹ • (f (a + t) - f a))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using hf.tendsto_slope_zero
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnorm : Tendsto (fun t : ℝ => ‖t⁻¹ • (f (a + t) - f a)‖)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using hslope.norm
    refine hnorm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := by
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using ht
    rw [hfa, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, smul_eq_mul]
    simp [abs_mul]
  have hA : HasDerivAt (fun x : ℝ => x) 1 0 ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    constructor
    · convert hasDerivAt_id (0 : ℝ) using 1
      funext x
      rfl
    · simpa using not_differentiableAt_abs_zero
  have hD : HasDerivAt (fun x : ℝ => x) 1 0 ∧ (fun x : ℝ => x) 0 = 0 ∧
      (1 : ℝ) ≠ 0 ∧ ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    exact ⟨hA.1, rfl, by norm_num, hA.2⟩
  have h15_abs : ∀ x : ℝ, |f15 x| = 1 := by
    intro x
    unfold f15
    split_ifs <;> norm_num
  have h15_diff : DifferentiableAt ℝ (fun x : ℝ => |f15 x|) 0 := by
    have heq : (fun x : ℝ => |f15 x|) = fun _ => (1 : ℝ) := by
      funext x
      exact h15_abs x
    rw [heq]
    exact differentiableAt_const (1 : ℝ)
  have h15_notdiff : ¬ DifferentiableAt ℝ f15 0 := by
    let v : ℕ → ℝ := fun n => -(1 / ((n : ℝ) + 1))
    have hv_pos : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hv : Tendsto v atTop (𝓝 0) := by
      simpa [v] using hv_pos.neg
    have hconst : Tendsto (fun n : ℕ => f15 (v n)) atTop (𝓝 (-1 : ℝ)) := by
      have heq : (fun n : ℕ => f15 (v n)) = fun _ => (-1 : ℝ) := by
        funext n
        have hvneg : v n < 0 := by
          have hpos : 0 < 1 / ((n : ℝ) + 1) := by
            have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            exact div_pos one_pos (by linarith)
          unfold v
          linarith
        unfold f15
        simp [hvneg]
      rw [heq]
      exact tendsto_const_nhds
    intro hdiff
    have hcont : ContinuousAt f15 (0 : ℝ) := hdiff.continuousAt
    have hcomp : Tendsto (fun n : ℕ => f15 (v n)) atTop (𝓝 (f15 0)) :=
      hcont.tendsto.comp hv
    have hf0 : f15 0 = (1 : ℝ) := by simp [f15]
    rw [hf0] at hcomp
    have huniq : (1 : ℝ) = -1 := tendsto_nhds_unique hcomp hconst
    norm_num at huniq
  exact ⟨hC, hA, hD, h15_abs, h15_diff, h15_notdiff⟩

end

end awesome_exams.ma117.midterm.y2024_fall.p1_5
