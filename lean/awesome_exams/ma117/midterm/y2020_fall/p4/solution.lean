module

public import awesome_exams.ma117.midterm.y2020_fall.p4.statement
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic


set_option linter.style.header false
set_option linter.dupNamespace false

open MeasureTheory Filter Topology Set
namespace awesome_exams.ma117.midterm.y2020_fall.p4

public section

private lemma integral_sqrt_zero_one : (∫ u in (0 : ℝ)..1, Real.sqrt u) = 2 / 3 := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => (2 / 3) * u ^ ((3 : ℝ) / 2)) (Real.sqrt u) u := by
    intro u _
    have hpow : HasDerivAt (fun u : ℝ => u ^ ((3 : ℝ) / 2))
        (((3 : ℝ) / 2) * u ^ ((3 : ℝ) / 2 - 1)) u :=
      Real.hasDerivAt_rpow_const (x := u) (p := (3 : ℝ) / 2) (Or.inr (by norm_num))
    have hmul := hpow.const_mul (2 / 3 : ℝ)
    convert hmul using 1
    · rw [Real.sqrt_eq_rpow]
      have h32 : ((3 : ℝ) / 2 - 1) = (1 : ℝ) / 2 := by norm_num
      rw [h32]
      ring
  have hint : IntervalIntegrable (fun u : ℝ => Real.sqrt u) volume (0 : ℝ) 1 :=
    Real.continuous_sqrt.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num [Real.one_rpow, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]

private lemma integral_x_sqrt :
    (∫ x in (0 : ℝ)..1, x * Real.sqrt (1 - x ^ 2)) = 1 / 3 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h := (hasDerivAt_const x (1 : ℝ)).sub h1
    convert h using 1
    ring
  have h'cont : ContinuousOn (fun x : ℝ => -2 * x) (uIcc (0 : ℝ) 1) := by fun_prop
  have hg : Continuous (fun u : ℝ => Real.sqrt u) := Real.continuous_sqrt
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
    (f := fun x : ℝ => 1 - x ^ 2) (f' := fun x => -2 * x) (g := fun u : ℝ => Real.sqrt u)
    hderiv h'cont hg
  have hcongr : (fun x : ℝ => Real.sqrt (1 - x ^ 2) * (-2 * x))
      = fun x : ℝ => (-2) * (x * Real.sqrt (1 - x ^ 2)) := by
    funext x; ring
  simp only [Function.comp_apply] at hsub
  rw [hcongr] at hsub
  rw [intervalIntegral.integral_const_mul] at hsub
  norm_num at hsub
  rw [intervalIntegral.integral_symm (0 : ℝ) 1] at hsub
  rw [integral_sqrt_zero_one] at hsub
  linarith

private lemma integral_sqrt_one_sub_sq_zero_one :
    (∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2)) = Real.pi / 4 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ => Real.sin x) (Real.cos x) x := by
    intro x _
    exact Real.hasDerivAt_sin x
  have h'cont : ContinuousOn (fun x : ℝ => Real.cos x) (uIcc (0 : ℝ) (Real.pi / 2)) := by
    fun_prop
  have hg : Continuous (fun u : ℝ => Real.sqrt (1 - u ^ 2)) := by fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi / 2)
    (f := fun x : ℝ => Real.sin x) (f' := fun x => Real.cos x)
    (g := fun u : ℝ => Real.sqrt (1 - u ^ 2)) hderiv h'cont hg
  rw [Real.sin_zero, Real.sin_pi_div_two] at hsub
  simp only [Function.comp_apply] at hsub
  have hcongr : EqOn (fun x : ℝ => Real.sqrt (1 - Real.sin x ^ 2) * Real.cos x)
      (fun x : ℝ => Real.cos x ^ 2) (uIcc (0 : ℝ) (Real.pi / 2)) := by
    intro x hx
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hx
    have hcos_nonneg : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
    have hsq : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by
      have := Real.sin_sq x
      linarith
    change Real.sqrt (1 - Real.sin x ^ 2) * Real.cos x = Real.cos x ^ 2
    rw [hsq, Real.sqrt_sq hcos_nonneg]
    ring
  have hleft := intervalIntegral.integral_congr (μ := volume) hcongr
  calc (∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2))
      = ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ 2 := by
        rw [← hsub, hleft]
    _ = Real.pi / 4 := by
        rw [integral_cos_sq]
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
        ring

theorem p4_1 : p4_1_stmt := by
  unfold p4_1_stmt
  have hcongr : (∫ x in (0 : ℝ)..(2 * Real.pi), |Real.sin x ^ 2 - Real.cos x ^ 2|)
      = ∫ x in (0 : ℝ)..(2 * Real.pi), |Real.cos (2 * x)| := by
    apply intervalIntegral.integral_congr
    intro x _
    change |Real.sin x ^ 2 - Real.cos x ^ 2| = |Real.cos (2 * x)|
    rw [Real.cos_two_mul', abs_sub_comm]
  rw [hcongr]
  let f : ℝ → ℝ := fun x => |Real.cos (2 * x)|
  have hper : Function.Periodic f (Real.pi / 2) := by
    intro x
    have harg : 2 * (x + Real.pi / 2) = 2 * x + Real.pi := by ring
    dsimp [f]
    rw [harg, Real.cos_add_pi, abs_neg]
  have hcont : Continuous f := by
    dsimp [f]; fun_prop
  have hint : ∀ t₁ t₂ : ℝ, IntervalIntegrable f volume t₁ t₂ := fun t₁ t₂ =>
    hcont.intervalIntegrable t₁ t₂
  have hperint := hper.intervalIntegral_add_zsmul_eq 4 0 hint
  have hb : (0 : ℝ) + (4 : ℤ) • (Real.pi / 2) = 2 * Real.pi := by
    rw [zsmul_eq_mul]
    norm_num
    ring
  have hT : (0 : ℝ) + Real.pi / 2 = Real.pi / 2 := by ring
  rw [hb, hT] at hperint
  have hfour : (4 : ℤ) • (∫ x in (0 : ℝ)..(Real.pi / 2), f x)
      = 4 * ∫ x in (0 : ℝ)..(Real.pi / 2), f x := by
    rw [zsmul_eq_mul]
    norm_num
  rw [hperint, hfour]
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi / 4)
  have hb1 : (0 : ℝ) + Real.pi / 2 = Real.pi / 2 := by ring
  have hb2 : (-Real.pi / 4) + Real.pi / 2 = Real.pi / 4 := by ring
  rw [hb1, hb2] at hshift
  have hcos_int : (∫ x in (-Real.pi / 4)..(Real.pi / 4), f x)
      = ∫ x in (-Real.pi / 4)..(Real.pi / 4), Real.cos (2 * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi / 4 ≤ Real.pi / 4)] at hx
    have hx2 : 2 * x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    dsimp [f]
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hx2)]
  have hcalc : (∫ x in (-Real.pi / 4)..(Real.pi / 4), Real.cos (2 * x)) = 1 := by
    have hderiv : ∀ x ∈ uIcc (-Real.pi / 4) (Real.pi / 4),
        HasDerivAt (fun x : ℝ => (1 / 2) * Real.sin (2 * x)) (Real.cos (2 * x)) x := by
      intro x _
      have hinner : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id' (x := x)).const_mul 2
      have hcomp : HasDerivAt (fun y : ℝ => Real.sin (2 * y)) (Real.cos (2 * x) * 2) x :=
        hinner.sin
      have hmul := hcomp.const_mul (1 / 2 : ℝ)
      convert hmul using 1
      ring
    have hint2 : IntervalIntegrable (fun x : ℝ => Real.cos (2 * x)) volume
        (-Real.pi / 4) (Real.pi / 4) := by
      have hc : Continuous (fun x : ℝ => Real.cos (2 * x)) := by fun_prop
      exact hc.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
    have h1 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    have h2 : 2 * (-Real.pi / 4) = -(Real.pi / 2) := by ring
    simp [h1, h2, Real.sin_neg]
    norm_num
  rw [hshift, hcos_int, hcalc]
  norm_num

theorem p4_2 : p4_2_stmt := by
  unfold p4_2_stmt
  have hcont_x : Continuous (fun x : ℝ => x * Real.sqrt (1 - x ^ 2)) := by fun_prop
  have hcont_s : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2)) := by fun_prop
  have hsplit : (∫ x in (0 : ℝ)..1, (x + 2) * Real.sqrt (1 - x ^ 2))
      = (∫ x in (0 : ℝ)..1, x * Real.sqrt (1 - x ^ 2))
        + 2 * ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
    have hfun : (fun x : ℝ => (x + 2) * Real.sqrt (1 - x ^ 2))
        = fun x : ℝ => x * Real.sqrt (1 - x ^ 2) + 2 * Real.sqrt (1 - x ^ 2) := by
      funext x; ring
    rw [hfun]
    rw [intervalIntegral.integral_add (hcont_x.intervalIntegrable _ _)
      ((hcont_s.const_mul 2).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const_mul]
  rw [hsplit, integral_x_sqrt, integral_sqrt_one_sub_sq_zero_one]
  ring

end

end awesome_exams.ma117.midterm.y2020_fall.p4
