module

public import awesome_exams.ma117.midterm.y2022_fall.p1_1.statement
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.GDelta.MetrizableSpace

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p1_1

open Filter Topology MeasureTheory

public section

theorem p1_1 : p1_1_stmt := by
  let h : ℝ → ℝ := fun x => Real.sqrt (Real.sin x + 2)
  have hnot_abs : ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    simpa using not_differentiableAt_abs_zero
  have hh_deriv : HasDerivAt h (1 / (2 * Real.sqrt 2)) 0 := by
    have hsin : HasDerivAt (fun x : ℝ => Real.sin x + 2) (Real.cos 0) 0 :=
      (Real.hasDerivAt_sin 0).add_const 2
    have hzero : Real.sin 0 + 2 ≠ 0 := by norm_num [Real.sin_zero]
    have hsqrt := hsin.sqrt hzero
    have htgt : Real.cos 0 / (2 * Real.sqrt (Real.sin 0 + 2)) = 1 / (2 * Real.sqrt 2) := by
      rw [Real.sin_zero, Real.cos_zero]
      norm_num
    rw [htgt] at hsqrt
    exact hsqrt
  have hd : DifferentiableAt ℝ h 0 := hh_deriv.differentiableAt
  have hd0 : h 0 ≠ 0 := by
    have hval : h 0 = Real.sqrt 2 := by simp [h, Real.sin_zero]
    rw [hval]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hC : DifferentiableAt ℝ (fun x : ℝ => |x| * Real.sin x) 0 := by
    have hsinlim : Tendsto (fun t : ℝ => |Real.sin t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h := (Real.continuous_sin.continuousAt (x := (0 : ℝ))).tendsto.abs
      simpa [Real.sin_zero] using h.mono_left nhdsWithin_le_nhds
    have hsimp : Tendsto (fun t : ℝ => t⁻¹ • (|t| * Real.sin t))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t : ℝ => |Real.sin t|) ?_ hsinlim
      intro t
      rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_mul, abs_inv, abs_abs]
      by_cases ht : t = 0
      · subst t; simp
      · have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht
        rw [← mul_assoc, inv_mul_cancel₀ ht_abs, one_mul]
    have hlim : Tendsto (fun t : ℝ => t⁻¹ • (|0 + t| * Real.sin (0 + t) - |0| * Real.sin 0))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have heq :
          (fun t : ℝ =>
            t⁻¹ • (|0 + t| * Real.sin (0 + t) - |0| * Real.sin 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
            fun t : ℝ => t⁻¹ • (|t| * Real.sin t) := by
        filter_upwards with t
        simp
      exact Filter.Tendsto.congr' heq.symm hsimp
    have hd : HasDerivAt (fun x : ℝ => |x| * Real.sin x) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero (f := fun x : ℝ => |x| * Real.sin x) (x := (0 : ℝ))]
      exact hlim
    exact hd.differentiableAt
  have hnA : ¬ DifferentiableAt ℝ (fun x : ℝ => |x| * Real.sqrt (Real.sin x + 2)) 0 := by
    intro hf
    have hf' : DifferentiableAt ℝ (fun x : ℝ => |x| * h x) 0 := by simpa [h] using hf
    have hinv : DifferentiableAt ℝ (fun x : ℝ => (h x)⁻¹) 0 := hd.inv hd0
    have hprod : DifferentiableAt ℝ (fun x : ℝ => (|x| * h x) * (h x)⁻¹) 0 := hf'.mul hinv
    have hev : (fun x : ℝ => |x|) =ᶠ[𝓝 (0 : ℝ)]
        fun x : ℝ => (|x| * h x) * (h x)⁻¹ := by
      have hne_ev : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), h x ≠ 0 :=
        hd.continuousAt.eventually_ne hd0
      filter_upwards [hne_ev] with x hx
      rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
    exact hnot_abs (DifferentiableAt.congr_of_eventuallyEq hprod hev)
  have hnB : ¬ DifferentiableAt ℝ (fun x : ℝ => |x| + Real.sqrt (Real.sin x + 2)) 0 := by
    intro hf
    have hf' : DifferentiableAt ℝ (fun x : ℝ => |x| + h x) 0 := by simpa [h] using hf
    have hsub : DifferentiableAt ℝ (fun x : ℝ => (|x| + h x) - h x) 0 := hf'.sub hd
    have hev : (fun x : ℝ => |x|) =ᶠ[𝓝 (0 : ℝ)] fun x : ℝ => (|x| + h x) - h x :=
      Filter.Eventually.of_forall fun x => by simp
    exact hnot_abs (DifferentiableAt.congr_of_eventuallyEq hsub hev)
  have hnD : ¬ DifferentiableAt ℝ (fun x : ℝ => |x| + Real.sin x) 0 := by
    intro hf
    have hsind : DifferentiableAt ℝ Real.sin 0 := (Real.hasDerivAt_sin 0).differentiableAt
    have hsub : DifferentiableAt ℝ (fun x : ℝ => (|x| + Real.sin x) - Real.sin x) 0 :=
      hf.sub hsind
    have hev : (fun x : ℝ => |x|) =ᶠ[𝓝 (0 : ℝ)]
        fun x : ℝ => (|x| + Real.sin x) - Real.sin x :=
      Filter.Eventually.of_forall fun x => by simp
    exact hnot_abs (DifferentiableAt.congr_of_eventuallyEq hsub hev)
  exact ⟨hC, hnA, hnB, hnD⟩

end

end awesome_exams.ma117.midterm.y2022_fall.p1_1
