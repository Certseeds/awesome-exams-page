module

public import awesome_exams.ma101a.final.y2023_fall.p2.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2023_fall.p2

open Filter Set
open scoped Topology Interval

public section

/-! # 第 2 题解答：分段函数的导数 -/

private lemma hasDerivAt_f_zero : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have heq : (fun x : ℝ => slope f 0 x) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun x : ℝ => x * Real.sin (1 / Real.log |x|)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxne : x ≠ 0 := by simpa using hx
    rw [slope_def_field]
    simp only [f, hxne, ↓reduceIte, sub_zero, pow_two]
    field_simp [hxne]
  have hbound : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      ‖x * Real.sin (1 / Real.log |x|)‖ ≤ ‖x‖ := by
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hs : |Real.sin (1 / Real.log |x|)| ≤ 1 := Real.abs_sin_le_one _
    have hxabs : 0 ≤ |x| := abs_nonneg x
    calc
      |x| * |Real.sin (1 / Real.log |x|)| ≤ |x| * 1 :=
        mul_le_mul_of_nonneg_left hs hxabs
      _ = |x| := by ring
  have hnorm_tendsto : Tendsto (fun x : ℝ => ‖x‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.norm
  have hslope : Tendsto (fun x : ℝ => slope f 0 x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' (f := fun x : ℝ => slope f 0 x) ?_ hnorm_tendsto
    filter_upwards [heq, hbound] with x hx1 hx2
    rw [hx1]
    exact hx2
  exact hslope

private lemma hasDerivAt_f_ne {x : ℝ} (hx : x ≠ 0) (h1 : |x| ≠ 1) :
    HasDerivAt f
      (2 * x * Real.sin (1 / Real.log |x|) -
        x / (Real.log |x|) ^ 2 * Real.cos (1 / Real.log |x|)) x := by
  have hlog_ne : Real.log |x| ≠ 0 := by
    rw [Real.log_abs]
    exact Real.log_ne_zero.mpr ⟨hx, by intro hx1; apply h1; rw [hx1]; norm_num,
      by intro hxm1; apply h1; rw [hxm1]; norm_num⟩
  have hlogabs : HasDerivAt (fun y : ℝ => Real.log |y|) (1 / x) x := by
    have h := Real.hasDerivAt_log hx
    have hfun : (fun y : ℝ => Real.log |y|) = Real.log := by
      ext y; exact Real.log_abs y
    rw [hfun]
    simpa [one_div] using h
  have hu : HasDerivAt (fun y : ℝ => (Real.log |y|)⁻¹)
      (-(1 / x) / (Real.log |x|) ^ 2) x := hlogabs.inv hlog_ne
  have hufun : (fun y : ℝ => 1 / Real.log |y|) =
      fun y : ℝ => (Real.log |y|)⁻¹ := by
    ext y; exact one_div _
  have hu' : HasDerivAt (fun y : ℝ => 1 / Real.log |y|)
      (-(1 / x) / (Real.log |x|) ^ 2) x := by
    rw [hufun]; exact hu
  have hsin := hu'.sin
  have hx2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hprod := hx2.mul hsin
  have hfun : (fun y : ℝ => y ^ 2 * Real.sin (1 / Real.log |y|)) =
      (fun y : ℝ => y ^ 2) * (fun y : ℝ => Real.sin (1 / Real.log |y|)) := by
    ext y; rfl
  rw [← hfun] at hprod
  have hval : 2 * x * Real.sin (1 / Real.log |x|) +
      x ^ 2 * (Real.cos (1 / Real.log |x|) * (-(1 / x) / (Real.log |x|) ^ 2))
      = 2 * x * Real.sin (1 / Real.log |x|) -
        x / (Real.log |x|) ^ 2 * Real.cos (1 / Real.log |x|) := by
    have hlog2 : (Real.log |x|) ^ 2 ≠ 0 := pow_ne_zero 2 hlog_ne
    field_simp [hx, hlog2]
    ring
  rw [hval] at hprod
  have hev : f =ᶠ[𝓝 x] (fun y : ℝ => y ^ 2 * Real.sin (1 / Real.log |y|)) := by
    have hne : ∀ᶠ y : ℝ in 𝓝 x, y ≠ 0 := by
      have hopen : IsOpen {y : ℝ | y ≠ 0} := isOpen_ne
      exact hopen.mem_nhds hx
    filter_upwards [hne] with y hy
    simp [f, hy]
  exact hprod.congr_of_eventuallyEq hev

theorem p2 : p2_stmt := by
  constructor
  · exact hasDerivAt_f_zero
  · intro x hx h1
    exact hasDerivAt_f_ne hx h1

end

end awesome_exams.ma101a.final.y2023_fall.p2
