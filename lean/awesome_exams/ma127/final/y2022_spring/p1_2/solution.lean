module

public import awesome_exams.ma127.final.y2022_spring.p1_2.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p1_2

open Filter
open scoped Topology

public section

private lemma f_zero : f ((0 : ℝ), (0 : ℝ)) = 0 := by
  unfold f
  simp

private lemma slice_y_zero (x : ℝ) : f (x, (0 : ℝ)) = 0 := by
  unfold f
  by_cases hx : x = 0
  · subst hx
    simp
  · have hne : (x, (0 : ℝ)) ≠ ((0 : ℝ), (0 : ℝ)) := by
      intro h
      exact hx (congrArg Prod.fst h)
    rw [ite_eq_right hne]
    simp

private lemma continuousAt_f_zero : ContinuousAt f ((0 : ℝ), (0 : ℝ)) := by
  have hbound : ∀ p : ℝ × ℝ, ‖f p‖ ≤ p.1 ^ 2 + p.2 ^ 2 := by
    intro p
    rw [Real.norm_eq_abs]
    by_cases hp : p = ((0 : ℝ), (0 : ℝ))
    · subst hp
      simp [f_zero]
    · have hf : f p = p.2 ^ 2 * Real.sin (1 / (p.1 ^ 2 + p.2 ^ 2)) := by
        unfold f
        rw [ite_eq_right hp]
      rw [hf, abs_mul, abs_of_nonneg (sq_nonneg p.2)]
      have hsin := Real.abs_sin_le_one (1 / (p.1 ^ 2 + p.2 ^ 2))
      have hmul : p.2 ^ 2 * |Real.sin (1 / (p.1 ^ 2 + p.2 ^ 2))| ≤ p.2 ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hsin (sq_nonneg p.2)
      have hsq : p.2 ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg p.1]
      have hmul' : p.2 ^ 2 * |Real.sin (1 / (p.1 ^ 2 + p.2 ^ 2))| ≤ p.2 ^ 2 := by
        simpa using hmul
      exact hmul'.trans hsq
  have hcontq : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have hq : Tendsto (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)
      (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℝ)) := by
    simpa using hcontq.tendsto ((0 : ℝ), (0 : ℝ))
  change Tendsto f (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (f ((0 : ℝ), (0 : ℝ))))
  rw [f_zero, tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq
    (Eventually.of_forall fun p => norm_nonneg (f p))
    (Eventually.of_forall hbound)

private lemma partialDerivExistsX_zero :
    partialDerivExistsX f ((0 : ℝ), (0 : ℝ)) := by
  unfold partialDerivExistsX
  have hslice : (fun x : ℝ => f (x, (0 : ℝ))) = fun _ : ℝ => 0 := by
    funext x
    exact slice_y_zero x
  rw [hslice]
  exact differentiableAt_const 0

private lemma partialDerivExistsY_zero :
    partialDerivExistsY f ((0 : ℝ), (0 : ℝ)) := by
  unfold partialDerivExistsY
  have hbound : ∀ y : ℝ,
      ‖slope (fun y : ℝ => f ((0 : ℝ), y)) 0 y‖ ≤ |y| := by
    intro y
    rw [Real.norm_eq_abs]
    by_cases hy : y = 0
    · subst hy
      simp
    · have hne : ((0 : ℝ), y) ≠ ((0 : ℝ), (0 : ℝ)) := by
        intro h
        exact hy (congrArg Prod.snd h)
      have hval : slope (fun y : ℝ => f ((0 : ℝ), y)) 0 y =
          y * Real.sin (1 / y ^ 2) := by
        rw [slope_def_module]
        simp only [f, ite_eq_right hne, ite_true, sub_zero, zero_pow two_ne_zero,
          zero_add, one_div, smul_eq_mul]
        field_simp [hy]
      rw [hval, abs_mul]
      have hsin := Real.abs_sin_le_one (1 / y ^ 2)
      calc
        |y| * |Real.sin (1 / y ^ 2)| ≤ |y| * 1 :=
          mul_le_mul_of_nonneg_left hsin (abs_nonneg y)
        _ = |y| := mul_one _
  have hlim : Tendsto (fun y : ℝ => slope (fun y : ℝ => f ((0 : ℝ), y)) 0 y)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hup : Tendsto (fun y : ℝ => |y|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h := (continuous_abs.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun y => norm_nonneg _)
      (Eventually.of_forall hbound)
  have hderiv : HasDerivAt (fun y : ℝ => f ((0 : ℝ), y)) 0 0 :=
    hasDerivAt_iff_tendsto_slope.mpr hlim
  exact hderiv.differentiableAt

private lemma deriv_slice_of_ne (x y : ℝ) (hy : y ≠ 0) :
    deriv (fun s : ℝ => f (s, y)) x =
      -(2 * x * y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 * Real.cos (1 / (x ^ 2 + y ^ 2)) := by
  have hDne : x ^ 2 + y ^ 2 ≠ 0 := by
    have : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    nlinarith [sq_nonneg x]
  have hD : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    exact h1.add_const (y ^ 2)
  have hinv : HasDerivAt (fun s : ℝ => (s ^ 2 + y ^ 2)⁻¹)
      (-(2 * x) / (x ^ 2 + y ^ 2) ^ 2) x := hD.inv hDne
  have hcomp := (Real.hasDerivAt_sin ((x ^ 2 + y ^ 2)⁻¹)).comp x hinv
  have hm := hcomp.const_mul (y ^ 2)
  have hm' : HasDerivAt (fun s : ℝ => y ^ 2 * Real.sin ((s ^ 2 + y ^ 2)⁻¹))
      (y ^ 2 * (Real.cos ((x ^ 2 + y ^ 2)⁻¹) * (-(2 * x) / (x ^ 2 + y ^ 2) ^ 2))) x := by
    simpa [Function.comp_def] using hm
  have hfun : (fun s : ℝ => f (s, y)) =
      fun s : ℝ => y ^ 2 * Real.sin ((s ^ 2 + y ^ 2)⁻¹) := by
    funext s
    unfold f
    have hne : (s, y) ≠ ((0 : ℝ), (0 : ℝ)) := by
      intro h
      exact hy (congrArg Prod.snd h)
    rw [ite_eq_right hne, one_div]
  rw [hfun, hm'.deriv, one_div]
  field_simp [hDne]

private lemma partialX_zero : partialX f ((0 : ℝ), (0 : ℝ)) = 0 := by
  unfold partialX
  have hslice : (fun x : ℝ => f (x, (0 : ℝ))) = fun _ : ℝ => 0 := by
    funext x
    exact slice_y_zero x
  rw [hslice]
  simp

private noncomputable def xSeq (n : ℕ) : ℝ :=
  1 / Real.sqrt (4 * Real.pi * (n + 1 : ℝ))

private lemma xSeq_pos (n : ℕ) : 0 < xSeq n := by
  unfold xSeq
  positivity

private lemma xSeq_sq (n : ℕ) :
    xSeq n ^ 2 = 1 / (4 * Real.pi * (n + 1 : ℝ)) := by
  unfold xSeq
  have hs : Real.sqrt (4 * Real.pi * (n + 1 : ℝ)) ^ 2 = 4 * Real.pi * (n + 1 : ℝ) :=
    Real.sq_sqrt (by positivity)
  field_simp
  rw [hs]

private lemma xSeq_deriv (n : ℕ) :
    deriv (fun s : ℝ => f (s, xSeq n)) (xSeq n) =
      - Real.sqrt (4 * Real.pi * (n + 1 : ℝ)) / 2 := by
  have hxne : xSeq n ≠ 0 := (xSeq_pos n).ne'
  rw [deriv_slice_of_ne (xSeq n) (xSeq n) hxne]
  have harg : 1 / (xSeq n ^ 2 + xSeq n ^ 2) =
      ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [xSeq_sq n]
    have hk : (n + 1 : ℝ) ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hk, hpi]
    push_cast
    ring
  have hcos : Real.cos (1 / (xSeq n ^ 2 + xSeq n ^ 2)) = 1 := by
    rw [harg]
    exact Real.cos_nat_mul_two_pi (n + 1)
  rw [hcos]
  have hval : -(2 * xSeq n * xSeq n ^ 2) / (xSeq n ^ 2 + xSeq n ^ 2) ^ 2 * 1 =
      - (1 / (2 * xSeq n)) := by
    field_simp [hxne]
    ring
  rw [hval]
  unfold xSeq
  have hsne : Real.sqrt (4 * Real.pi * (n + 1 : ℝ)) ≠ 0 := by positivity
  field_simp [hsne]

private lemma xSeq_tendsto_zero : Tendsto xSeq atTop (𝓝 (0 : ℝ)) := by
  have hnat : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1 : Tendsto (fun n : ℕ => n + 1) atTop atTop)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have hlin : Tendsto (fun n : ℕ => 4 * Real.pi * (n + 1 : ℝ)) atTop atTop :=
    hnat.const_mul_atTop (by positivity : (0 : ℝ) < 4 * Real.pi)
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (4 * Real.pi * (n + 1 : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlin
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (4 * Real.pi * (n + 1 : ℝ)))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hsqrt
  unfold xSeq
  simpa [one_div] using hinv

private lemma partialX_line_tendsto_atTop :
    Tendsto (fun n : ℕ => ‖partialX f (xSeq n, xSeq n)‖) atTop atTop := by
  have hnat : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1 : Tendsto (fun n : ℕ => n + 1) atTop atTop)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have hlin : Tendsto (fun n : ℕ => 4 * Real.pi * (n + 1 : ℝ)) atTop atTop :=
    hnat.const_mul_atTop (by positivity : (0 : ℝ) < 4 * Real.pi)
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (4 * Real.pi * (n + 1 : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlin
  have hdiv : Tendsto (fun n : ℕ => Real.sqrt (4 * Real.pi * (n + 1 : ℝ)) / 2) atTop atTop :=
    hsqrt.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  refine hdiv.congr' (Eventually.of_forall fun n => ?_)
  change Real.sqrt (4 * Real.pi * (n + 1 : ℝ)) / 2 = ‖partialX f (xSeq n, xSeq n)‖
  have hval : partialX f (xSeq n, xSeq n) = - Real.sqrt (4 * Real.pi * (n + 1 : ℝ)) / 2 := by
    unfold partialX
    exact xSeq_deriv n
  rw [hval, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

theorem p1_2 : p1_2_stmt := by
  refine ⟨continuousAt_f_zero, partialDerivExistsX_zero, partialDerivExistsY_zero, ?_⟩
  intro hcont
  have hpairs : Tendsto (fun n : ℕ => (xSeq n, xSeq n)) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    xSeq_tendsto_zero.prodMk_nhds xSeq_tendsto_zero
  have hseq0 : Tendsto (fun n : ℕ => partialX f (xSeq n, xSeq n)) atTop (𝓝 (0 : ℝ)) := by
    have h := (hcont.tendsto).comp hpairs
    simpa [Function.comp_def, partialX_zero] using h
  have hnorm0 : Tendsto (fun n : ℕ => ‖partialX f (xSeq n, xSeq n)‖) atTop (𝓝 (0 : ℝ)) := by
    have h := hseq0.norm
    simpa using h
  exact (not_tendsto_nhds_of_tendsto_atTop partialX_line_tendsto_atTop (0 : ℝ)) hnorm0

end

end awesome_exams.ma127.final.y2022_spring.p1_2
