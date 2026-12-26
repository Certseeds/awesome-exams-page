module

public import awesome_exams.ma127.midterm.y2025_spring.p1_2.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p1_2

@[expose] public section

open Filter
open scoped Topology

theorem p1_2 : p1_2_stmt := by
  intro k
  have hbound : ∀ᶠ p : ℝ × ℝ in 𝓝[≠] ((0 : ℝ), (0 : ℝ)),
      ‖p.1 * p.2 ^ 2 * Real.sin (k * p.1) / (p.1 ^ 2 + p.2 ^ 4)‖ ≤ |k| * p.2 ^ 2 := by
    filter_upwards [self_mem_nhdsWithin (s := ({((0 : ℝ), (0 : ℝ))}ᶜ : Set (ℝ × ℝ)))] with p hp
    have hpne : p ≠ ((0 : ℝ), (0 : ℝ)) := by simpa using hp
    have hD : 0 < p.1 ^ 2 + p.2 ^ 4 := by
      have h1 : 0 ≤ p.1 ^ 2 := sq_nonneg p.1
      have h2 : 0 ≤ p.2 ^ 4 := by positivity
      have hne0 : p.1 ^ 2 + p.2 ^ 4 ≠ 0 := by
        intro hzero
        apply hpne
        have hp1sq : p.1 ^ 2 = 0 := by nlinarith
        have hp2four : p.2 ^ 4 = 0 := by nlinarith
        have hp1 : p.1 = 0 := by simpa using sq_eq_zero_iff.mp hp1sq
        have hp2sq : p.2 ^ 2 = 0 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul] at hp2four
          exact sq_eq_zero_iff.mp hp2four
        have hp2 : p.2 = 0 := sq_eq_zero_iff.mp hp2sq
        ext <;> simp [hp1, hp2]
      exact lt_of_le_of_ne (add_nonneg h1 h2) (Ne.symm hne0)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have hsin : |Real.sin (k * p.1)| ≤ |k * p.1| := Real.abs_sin_le_abs
    rw [abs_mul] at hsin
    calc |p.1 * p.2 ^ 2 * Real.sin (k * p.1)|
        = |p.1| * p.2 ^ 2 * |Real.sin (k * p.1)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p.2)]
      _ ≤ |p.1| * p.2 ^ 2 * (|k| * |p.1|) := by
            gcongr
      _ = |k| * p.2 ^ 2 * p.1 ^ 2 := by
            ring_nf
            rw [sq_abs p.1]
            ring
      _ ≤ |k| * p.2 ^ 2 * (p.1 ^ 2 + p.2 ^ 4) := by
            gcongr
            nlinarith [show (0 : ℝ) ≤ p.2 ^ 4 by positivity]
  have hlim_bound : Tendsto (fun p : ℝ × ℝ => |k| * p.2 ^ 2)
      (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
    have hp2 : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 0) :=
      (continuous_snd.tendsto ((0 : ℝ), (0 : ℝ))).mono_left nhdsWithin_le_nhds
    have hsq : Tendsto (fun p : ℝ × ℝ => p.2 ^ 2) (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
      simpa using hp2.pow 2
    simpa using hsq.const_mul |k|
  exact squeeze_zero_norm' hbound hlim_bound

end

end awesome_exams.ma127.midterm.y2025_spring.p1_2
