module

public import awesome_exams.ma117.midterm.y2025_fall.p1_5.statement
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2025_fall.p1_5

open Filter Topology

public section

theorem p1_5 : p1_5_stmt := by
  intro f a hdiff hnot
  have hfa : f a = 0 := by
    by_contra hne
    have hcont : ContinuousAt f a := hdiff.continuousAt
    have habs : DifferentiableAt ℝ (fun x => |f x|) a := by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hev : ∀ᶠ x in 𝓝 a, f x < 0 :=
          hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg)
        have heq : (fun x : ℝ => |f x|) =ᶠ[𝓝 a] (fun x : ℝ => -f x) :=
          hev.mono fun x hx => abs_of_neg hx
        exact hdiff.neg.congr_of_eventuallyEq heq
      · have hev : ∀ᶠ x in 𝓝 a, 0 < f x :=
          hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)
        have heq : (fun x : ℝ => |f x|) =ᶠ[𝓝 a] f :=
          hev.mono fun x hx => abs_of_pos hx
        exact hdiff.congr_of_eventuallyEq heq
    exact hnot habs
  refine ⟨hfa, ?_⟩
  intro hderiv0
  apply hnot
  have hderiv : HasDerivAt f 0 a := by
    have h := hdiff.hasDerivAt
    rwa [hderiv0] at h
  have hslope : Tendsto (fun t : ℝ => f (a + t) / t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := hderiv.tendsto_slope_zero
    simpa [hfa, smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  have hnorm : Tendsto (fun t : ℝ => |f (a + t) / t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using hslope.abs
  have hrat : Tendsto (fun t : ℝ => |f (a + t)| / t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hnorm
    simp [abs_div]
  have hslope_abs : HasDerivAt (fun x => |f x|) 0 a := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa [hfa, smul_eq_mul, div_eq_mul_inv, mul_comm] using hrat
  exact hslope_abs.differentiableAt

end

end awesome_exams.ma117.midterm.y2025_fall.p1_5
