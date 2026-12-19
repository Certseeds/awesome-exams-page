module

public import awesome_exams.ma101a.final.y2020_fall.p8.statement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2020_fall.p8

open Set Filter
open scoped Topology

public section

private noncomputable def fstar (x : ℝ) : ℝ :=
  if x ≤ 0 then Real.exp x else Real.sqrt (1 + 2 * x)

private lemma admissibility_bound (f : ℝ → ℝ) (h : Admissible f) :
    f 2020 ≤ Real.sqrt 4041 := by
  rcases h with ⟨hpos, hdiff, hf0, hbound⟩
  let g : ℝ → ℝ := fun x => (f x) ^ 2
  have hgderiv (x : ℝ) : HasDerivAt g (2 * f x * deriv f x) x := by
    have hf : HasDerivAt f (deriv f x) x := (hdiff x).hasDerivAt
    have h := hf.pow 2
    change HasDerivAt (fun y : ℝ => (f y) ^ 2) (2 * f x * deriv f x) x
    convert h using 1
    ring
  have hgdiff (x : ℝ) : DifferentiableAt ℝ g x := (hgderiv x).differentiableAt
  have hbound_g : ∀ x ∈ Set.Icc (0 : ℝ) 2020, ‖deriv g x‖ ≤ 2 := by
    intro x _
    have hder : deriv g x = 2 * f x * deriv f x := (hgderiv x).deriv
    have hfxpos : 0 < f x := hpos x
    rw [Real.norm_eq_abs, hder]
    have h1 : |2 * f x * deriv f x| = 2 * f x * |deriv f x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hfxpos]
    rw [h1]
    have hb := hbound x
    have hmul : f x * |deriv f x| ≤ f x * (1 / f x) :=
      mul_le_mul_of_nonneg_left hb (le_of_lt hfxpos)
    have hcancel : f x * (1 / f x) = 1 := by field_simp [hfxpos.ne']
    rw [hcancel] at hmul
    linarith
  have hval := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (G := ℝ)
    (s := Set.Icc (0 : ℝ) 2020) (f := g) (C := 2)
    (x := (0 : ℝ)) (y := (2020 : ℝ))
    (fun x _ => hgdiff x) hbound_g (convex_Icc _ _) (by norm_num) (by norm_num)
  have hnorm : ‖(2020 : ℝ) - 0‖ = 2020 := by norm_num [Real.norm_eq_abs]
  rw [hnorm, Real.norm_eq_abs] at hval
  have hupper : g 2020 - g 0 ≤ 4040 := by
    have := (abs_le.mp hval).2
    norm_num at this ⊢
    exact this
  have hg0 : g 0 = 1 := by simp [g, hf0]
  have hg_le : g 2020 ≤ 4041 := by linarith
  have hsq : (f 2020) ^ 2 ≤ 4041 := by simpa [g] using hg_le
  have hf_nonneg : 0 ≤ f 2020 := le_of_lt (hpos 2020)
  rw [← Real.sqrt_sq hf_nonneg]
  exact Real.sqrt_le_sqrt hsq

private lemma fstar_admissible : Admissible fstar := by
  have hpos : ∀ x : ℝ, 0 < fstar x := by
    intro x
    dsimp [fstar]
    split_ifs with hx
    · exact Real.exp_pos x
    · have hx' : 0 < x := lt_of_not_ge hx
      have : 0 < 1 + 2 * x := by linarith
      exact Real.sqrt_pos.mpr this
  have hf0 : fstar 0 = 1 := by simp [fstar]
  have hderiv_neg (x : ℝ) (hx : x < 0) : HasDerivAt fstar (Real.exp x) x := by
    have hev : fstar =ᶠ[𝓝 x] Real.exp := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      have hyneg : y < 0 := by simpa using hy
      simp [fstar, le_of_lt hyneg]
    exact (Real.hasDerivAt_exp x).congr_of_eventuallyEq hev
  have hderiv_pos (x : ℝ) (hx : 0 < x) :
      HasDerivAt fstar (1 / Real.sqrt (1 + 2 * x)) x := by
    have hev : fstar =ᶠ[𝓝 x] fun y : ℝ => Real.sqrt (1 + 2 * y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have hy0 : 0 < y := by simpa using hy
      simp [fstar, not_le.mpr hy0]
    have hlin : HasDerivAt (fun y : ℝ => 1 + 2 * y) 2 x :=
      (hasDerivAt_const_mul (x := x) 2).const_add 1
    have hpos1 : 1 + 2 * x ≠ 0 := by linarith
    have hraw := hlin.sqrt hpos1
    have hfun : HasDerivAt (fun y : ℝ => Real.sqrt (1 + 2 * y))
        (1 / Real.sqrt (1 + 2 * x)) x := by
      convert hraw using 1
      have hsq : Real.sqrt (1 + 2 * x) ≠ 0 := by positivity
      field_simp [hsq]
    exact hfun.congr_of_eventuallyEq hev
  have hleft : Tendsto (slope fstar 0) (𝓝[<] (0 : ℝ)) (𝓝 1) := by
    have hexp : Tendsto (slope Real.exp 0) (𝓝[<] (0 : ℝ)) (𝓝 1) := by
      have h := (Real.hasDerivAt_exp 0).tendsto_slope.mono_left (nhdsLT_le_nhdsNE 0)
      simpa using h
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hyneg : y < 0 := by simpa using hy
    simp [slope_def_field, fstar, le_of_lt hyneg, Real.exp_zero]
  have hright : Tendsto (slope fstar 0) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlin : HasDerivAt (fun y : ℝ => 1 + 2 * y) 2 0 :=
      (hasDerivAt_const_mul (x := (0 : ℝ)) 2).const_add 1
    have hraw := hlin.sqrt (by norm_num : (1 + 2 * (0 : ℝ)) ≠ 0)
    have hsqrt0 : HasDerivAt (fun y : ℝ => Real.sqrt (1 + 2 * y)) 1 0 := by
      convert hraw using 1
      norm_num [Real.sqrt_one]
    have hsqrt_slope : Tendsto (slope (fun y : ℝ => Real.sqrt (1 + 2 * y)) 0)
        (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      hsqrt0.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
    refine hsqrt_slope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hypos : 0 < y := by simpa using hy
    simp [slope_def_field, fstar, not_le.mpr hypos, Real.sqrt_one]
  have h0deriv : HasDerivAt fstar 1 0 :=
    hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨hleft, hright⟩
  have hdiff : Differentiable ℝ fstar := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact (hderiv_neg x hx).differentiableAt
    · exact h0deriv.differentiableAt
    · exact (hderiv_pos x hx).differentiableAt
  have hbd : ∀ x : ℝ, |deriv fstar x| ≤ 1 / fstar x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hd : deriv fstar x = Real.exp x := (hderiv_neg x hx).deriv
      have hf : fstar x = Real.exp x := by simp [fstar, le_of_lt hx]
      rw [hd, hf, abs_of_pos (Real.exp_pos x), one_div]
      have hle : Real.exp x ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
      linarith
    · have hd : deriv fstar 0 = 1 := h0deriv.deriv
      rw [hd, hf0]
      norm_num
    · have hd : deriv fstar x = 1 / Real.sqrt (1 + 2 * x) := (hderiv_pos x hx).deriv
      have hf : fstar x = Real.sqrt (1 + 2 * x) := by
        simp [fstar, not_le.mpr hx]
      have hposx : 0 < Real.sqrt (1 + 2 * x) := by
        apply Real.sqrt_pos.mpr
        linarith
      rw [hd, abs_of_pos (div_pos one_pos hposx), hf]
  exact ⟨hpos, hdiff, hf0, hbd⟩

private lemma fstar_at_2020 : fstar 2020 = Real.sqrt 4041 := by
  norm_num [fstar]

/-- 第 8 题：$f(2020)$ 的最大可取值是 $\sqrt{4041}$。 -/
theorem p8 : p8_stmt := by
  refine ⟨?_, ?_⟩
  · intro f hf
    exact admissibility_bound f hf
  · exact ⟨fstar, fstar_admissible, fstar_at_2020⟩

end

end awesome_exams.ma101a.final.y2020_fall.p8
