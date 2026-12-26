module

public import awesome_exams.ma117.midterm.y2021_fall.p4.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p4

open Filter Topology MeasureTheory Set

public section

private lemma exists_hasDerivAt_of_eq
    {y : ℝ → ℝ}
    (heq : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, y x ^ 3 + y x = 2 * Real.cos x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt y (-2 * Real.sin x₀ / (3 * (y x₀) ^ 2 + 1)) x₀ := by
  let P : ℝ → ℝ := fun t => t ^ 2 + t * (y x₀) + (y x₀) ^ 2 + 1
  let B : ℝ → ℝ := fun x => P (y x)
  have hB_ge : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 1 ≤ B x := by
    intro x hx
    dsimp only [B, P]
    nlinarith [sq_nonneg (y x + y x₀ / 2), sq_nonneg (y x₀)]
  have hB_pos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < B x := by
    intro x hx
    have := hB_ge x hx
    linarith
  have hident : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      (y x - y x₀) * B x = 2 * (Real.cos x - Real.cos x₀) := by
    intro x hx
    have h1 := heq x hx
    have h0 := heq x₀ hx₀
    calc (y x - y x₀) * B x
        = (y x) ^ 3 + y x - ((y x₀) ^ 3 + y x₀) := by
            dsimp only [B, P]
            ring
      _ = 2 * Real.cos x - 2 * Real.cos x₀ := by rw [h1, h0]
      _ = 2 * (Real.cos x - Real.cos x₀) := by ring
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 x₀ :=
    Ioo_mem_nhds (by linarith [hx₀.1]) (by linarith [hx₀.2])
  have hcos_cont : ContinuousAt (fun x : ℝ => Real.cos x - Real.cos x₀) x₀ := by
    exact Real.continuous_cos.continuousAt.sub continuousAt_const
  have hlim_cos : Tendsto (fun x : ℝ => |Real.cos x - Real.cos x₀|) (𝓝 x₀) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.cos x - Real.cos x₀) (𝓝 x₀)
        (𝓝 (Real.cos x₀ - Real.cos x₀)) := hcos_cont.tendsto
    simpa using h.abs
  have hlim_rhs : Tendsto (fun x : ℝ => 2 * |Real.cos x - Real.cos x₀|) (𝓝 x₀) (𝓝 0) := by
    have h := hlim_cos.const_mul 2
    simpa using h
  have hbound : ∀ᶠ x in 𝓝 x₀,
      |y x - y x₀| ≤ 2 * |Real.cos x - Real.cos x₀| := by
    filter_upwards [show ∀ᶠ x in 𝓝 x₀, x ∈ Set.Ioo (-1 : ℝ) 1 from hmem] with x hx
    have h1 := hident x hx
    have hB1 := hB_ge x hx
    have hB0 : 0 ≤ B x := le_trans zero_le_one hB1
    calc |y x - y x₀| ≤ |y x - y x₀| * B x := by
          nlinarith [abs_nonneg (y x - y x₀), hB1]
      _ = |(y x - y x₀) * B x| := by
          rw [abs_mul, abs_of_nonneg hB0]
      _ = 2 * |Real.cos x - Real.cos x₀| := by
          rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hlim_abs : Tendsto (fun x : ℝ => |y x - y x₀|) (𝓝 x₀) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound hlim_rhs
  have hlim_sub : Tendsto (fun x : ℝ => y x - y x₀) (𝓝 x₀) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using hlim_abs
  have hcont : ContinuousAt y x₀ := by
    have h := hlim_sub.add
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => y x₀) (𝓝 x₀) (𝓝 (y x₀)))
    simpa only [ContinuousAt, Pi.add_apply, sub_add_cancel, zero_add] using h
  have hP_cont : Continuous P := by
    dsimp only [P]
    fun_prop
  have hB_cont : ContinuousAt B x₀ := by
    have h := hP_cont.continuousAt.comp hcont
    simpa only [B, Function.comp_def] using h
  have hBx₀ : B x₀ = 3 * (y x₀) ^ 2 + 1 := by
    dsimp only [B, P]
    ring
  have hBx₀_pos : 0 < B x₀ := by
    rw [hBx₀]
    positivity
  have hmemWH : ∀ᶠ x in 𝓝[≠] x₀, x ∈ Set.Ioo (-1 : ℝ) 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (show ∀ᶠ x in 𝓝 x₀, x ∈ Set.Ioo (-1 : ℝ) 1 from hmem)
  have hslope_eq : (slope y x₀) =ᶠ[𝓝[≠] x₀]
      fun x => slope (fun x : ℝ => 2 * Real.cos x) x₀ x / B x := by
    filter_upwards [self_mem_nhdsWithin, hmemWH] with x hxne hxmem
    have hxne' : x ≠ x₀ := hxne
    have hxsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hxne'
    have hB0 : B x ≠ 0 := ne_of_gt (hB_pos x hxmem)
    have hxid := hident x hxmem
    rw [slope_def_field, slope_def_field]
    field_simp [hxsub, hB0]
    linear_combination hxid
  have hcosSlope : Tendsto (slope (fun x : ℝ => 2 * Real.cos x) x₀) (𝓝[≠] x₀)
      (𝓝 (-2 * Real.sin x₀)) := by
    have hderiv := (Real.hasDerivAt_cos x₀).const_mul 2
    have hderiv' : HasDerivAt (fun x : ℝ => 2 * Real.cos x) (-2 * Real.sin x₀) x₀ := by
      convert hderiv using 1
      ring
    exact hderiv'.tendsto_slope
  have hB_tendsto : Tendsto B (𝓝[≠] x₀) (𝓝 (B x₀)) :=
    hB_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hRHS : Tendsto (fun x => slope (fun x : ℝ => 2 * Real.cos x) x₀ x / B x)
      (𝓝[≠] x₀) (𝓝 (-2 * Real.sin x₀ / (3 * (y x₀) ^ 2 + 1))) := by
    have h := hcosSlope.div hB_tendsto (ne_of_gt hBx₀_pos)
    convert h using 1
    rw [hBx₀]
  have hslope_tendsto : Tendsto (slope y x₀) (𝓝[≠] x₀)
      (𝓝 (-2 * Real.sin x₀ / (3 * (y x₀) ^ 2 + 1))) :=
    Filter.Tendsto.congr' hslope_eq.symm hRHS
  exact hasDerivAt_iff_tendsto_slope.mpr hslope_tendsto

theorem p4 : p4_stmt := by
  intro y hy0 hdiff0 _hdiffderiv0 heq
  have hderiv_y : ∀ x₀ ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt y (-2 * Real.sin x₀ / (3 * (y x₀) ^ 2 + 1)) x₀ :=
    fun x₀ hx₀ => exists_hasDerivAt_of_eq heq hx₀
  have hmem0 : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hy_deriv0 : deriv y 0 = 0 := by
    have h := (hderiv_y 0 (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)).deriv
    simpa [hy0, Real.sin_zero] using h
  let g : ℝ → ℝ := fun x => -2 * Real.sin x / (3 * (y x) ^ 2 + 1)
  have heq_deriv : deriv y =ᶠ[𝓝 (0 : ℝ)] g := by
    filter_upwards [show ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 from hmem0]
      with x hx
    exact (hderiv_y x hx).deriv
  have hy_has : HasDerivAt y (deriv y 0) 0 := hdiff0.hasDerivAt
  have hnum : HasDerivAt (fun x : ℝ => -2 * Real.sin x) (-2) 0 := by
    have h := (Real.hasDerivAt_sin (0 : ℝ)).const_mul (-2)
    simpa [Real.cos_zero] using h
  have hpow : HasDerivAt (fun x : ℝ => (y x) ^ 2) (2 * (y 0) * deriv y 0) 0 := by
    have h := hy_has.pow 2
    convert h using 1
    ring
  have hden : HasDerivAt (fun x : ℝ => 3 * (y x) ^ 2 + 1)
      (3 * (2 * (y 0) * deriv y 0)) 0 := by
    have h := hpow.const_mul 3
    exact h.add_const 1
  have hden_val : 3 * (y 0) ^ 2 + 1 = 4 := by
    rw [hy0]
    norm_num
  have hden_ne : (3 * (y 0) ^ 2 + 1) ≠ 0 := by
    rw [hden_val]
    norm_num
  have hquot : HasDerivAt g (-1 / 2) 0 := by
    have h := hnum.div hden hden_ne
    convert h using 1
    rw [hy0, Real.sin_zero, hy_deriv0]
    norm_num
  have hderiv_deriv : HasDerivAt (deriv y) (-1 / 2) 0 :=
    hquot.congr_of_eventuallyEq heq_deriv
  exact ⟨hy_deriv0, hderiv_deriv.deriv⟩

end

end awesome_exams.ma117.midterm.y2021_fall.p4
