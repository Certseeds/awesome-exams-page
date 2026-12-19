module

public import awesome_exams.ma101a.final.y2020_fall.p5.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2020_fall.p5

open MeasureTheory Set Filter
open scoped Topology

public section

/-- 5-1：令 $u=e^x$，原函数为 $\arctan(e^x)$。 -/
theorem p5_1 : p5_1_stmt := by
  unfold p5_1_stmt
  let F : ℝ → ℝ := fun x => Real.arctan (Real.exp x)
  have hF (x : ℝ) : HasDerivAt F (Real.exp x / (Real.exp (2 * x) + 1)) x := by
    have hcomp := (Real.hasDerivAt_arctan (Real.exp x)).comp x (Real.hasDerivAt_exp x)
    have hderiv : HasDerivAt F
        (1 / (1 + (Real.exp x) ^ 2) * Real.exp x) x := by
      simpa [F, Function.comp_def] using hcomp
    convert hderiv using 1
    have hexp2 : Real.exp (2 * x) = (Real.exp x) ^ 2 := by
      rw [show (2 * x : ℝ) = x + x by ring, Real.exp_add, sq]
    rw [hexp2]
    have hpos : Real.exp x ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hcont : Continuous fun x : ℝ => Real.exp x / (Real.exp (2 * x) + 1) := by
    apply Continuous.div (Real.continuous_exp)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const
    · intro x
      have hpos : 0 < Real.exp (2 * x) + 1 := by positivity
      exact hpos.ne'
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp x / (Real.exp (2 * x) + 1))
      volume (0 : ℝ) (Real.log 2) := hcont.intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := fun x : ℝ => Real.exp x / (Real.exp (2 * x) + 1))
    (fun x _ => hF x) hint
  rw [h]
  simp [F, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.arctan_one]

/-- 5-2：作代换 $x=\sin t$ 化为 $\int_0^{\pi/2}\cos^4 t\,dt$。 -/
theorem p5_2 : p5_2_stmt := by
  unfold p5_2_stmt
  let g : ℝ → ℝ := fun u => (1 - u ^ 2) ^ (3 / 2 : ℝ)
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ => Real.sin x) (Real.cos x) x :=
    fun x _ => Real.hasDerivAt_sin x
  have hcont : ContinuousOn (fun x : ℝ => Real.cos x) (Set.uIcc (0 : ℝ) (Real.pi / 2)) :=
    Real.continuous_cos.continuousOn
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := Real.pi / 2)
    (f := fun x : ℝ => Real.sin x) (f' := fun x : ℝ => Real.cos x) (g := g)
    hderiv hcont hg.continuousOn
  have hsub' : (∫ x in (0 : ℝ)..1, g x)
      = ∫ x in (0 : ℝ)..(Real.pi / 2),
          (g ∘ fun x : ℝ => Real.sin x) x * Real.cos x := by
    calc
      (∫ x in (0 : ℝ)..1, g x)
          = ∫ x in Real.sin 0..Real.sin (Real.pi / 2), g x := by
            rw [Real.sin_zero, Real.sin_pi_div_two]
      _ = ∫ x in (0 : ℝ)..(Real.pi / 2),
            (g ∘ fun x : ℝ => Real.sin x) x * Real.cos x := hsub.symm
  rw [hsub']
  have hcongr : (∫ x in (0 : ℝ)..(Real.pi / 2),
      (g ∘ fun x : ℝ => Real.sin x) x * Real.cos x)
      = ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ 4 := by
    apply intervalIntegral.integral_congr
    intro x hx
    simp only [Function.comp_apply]
    have hpi2 : 0 ≤ Real.pi / 2 := by positivity
    rw [uIcc_of_le hpi2] at hx
    have hcos0 : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
    have hcossq : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by
      have h := Real.sin_sq_add_cos_sq x
      linarith
    have hrpow : (Real.cos x ^ 2) ^ (3 / 2 : ℝ) = Real.cos x ^ 3 := by
      have h := Real.rpow_natCast_mul hcos0 2 (3 / 2 : ℝ)
      rw [show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = 3 by norm_num] at h
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      exact h.symm
    dsimp [g]
    rw [hcossq, hrpow]
    ring
  rw [hcongr]
  have h := integral_cos_pow (a := (0 : ℝ)) (b := Real.pi / 2) (n := 2)
  have hsq := integral_cos_sq (a := (0 : ℝ)) (b := Real.pi / 2)
  have hsqv : (∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ 2) = Real.pi / 4 := by
    rw [hsq]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
    ring
  rw [hsqv] at h
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero,
    zero_pow (by norm_num : 3 ≠ 0), mul_zero, sub_zero] at h
  have h4 : (∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ 4)
      = ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ (2 + 2) := by
    apply intervalIntegral.integral_congr
    intro x _
    norm_num
  rw [h4, h]
  norm_num
  ring

/-- 5-3：分部积分（直接验证原函数）。 -/
theorem p5_3 : p5_3_stmt := by
  unfold p5_3_stmt
  let F : ℝ → ℝ := fun x =>
    -(Real.log (x + 1)) / (2 * x ^ 2) +
      (1 / 2) * (-Real.log x - 1 / x + Real.log (x + 1))
  have hF (x : ℝ) (hx : 0 < x) :
      HasDerivAt F (Real.log (x + 1) / x ^ 3) x := by
    have h1 : HasDerivAt (fun y : ℝ => y + 1) 1 x := by
      simpa using (hasDerivAt_id x).add_const 1
    have hlog1 : HasDerivAt (fun y : ℝ => Real.log (y + 1)) (1 / (x + 1)) x := by
      have h := (Real.hasDerivAt_log (by linarith : x + 1 ≠ 0)).comp x h1
      simpa [Function.comp_def, one_div] using h
    have hlogx : HasDerivAt (fun y : ℝ => Real.log y) (1 / x) x := by
      have h := Real.hasDerivAt_log hx.ne'
      simpa [one_div] using h
    have hden_ne : 2 * x ^ 2 ≠ 0 := by positivity
    have hterm1 : HasDerivAt (fun y : ℝ => -(Real.log (y + 1)) / (2 * y ^ 2))
        (((-(1 / (x + 1))) * (2 * x ^ 2) - (-(Real.log (x + 1))) * (4 * x)) /
          (2 * x ^ 2) ^ 2) x := by
      have hnum : HasDerivAt (fun y : ℝ => -(Real.log (y + 1))) (-(1 / (x + 1))) x :=
        hlog1.neg
      have hden : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (4 * x) x := by
        have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        convert hpow.const_mul 2 using 1
        ring
      exact hnum.div hden hden_ne
    have hinv : HasDerivAt (fun y : ℝ => (y)⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
    have hnegdiv : HasDerivAt (fun y : ℝ => -(y⁻¹)) ((x ^ 2)⁻¹) x := by
      convert hinv.neg using 1
      ring
    have hbracket : HasDerivAt (fun y : ℝ => -Real.log y - 1 / y + Real.log (y + 1))
        (-(1 / x) + 1 / x ^ 2 + 1 / (x + 1)) x := by
      have h := (hlogx.neg.add hnegdiv).add hlog1
      convert h using 1
      · ext y
        simp [one_div, Pi.add_apply, sub_eq_add_neg]
      · simp [one_div]
    have hterm2 : HasDerivAt
        (fun y : ℝ => (1 / 2) * (-Real.log y - 1 / y + Real.log (y + 1)))
        ((1 / 2) * (-(1 / x) + 1 / x ^ 2 + 1 / (x + 1))) x := by
      have h := hbracket.const_mul (1 / 2)
      convert h using 1
    have hsum := hterm1.add hterm2
    convert hsum using 1
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
    have hx1 : x + 1 ≠ 0 := by linarith
    field_simp [hx2, hx.ne', hx1]
    ring
  have hub : Set.uIcc (1 : ℝ) 2 = Set.Icc (1 : ℝ) 2 := uIcc_of_le (by norm_num)
  have hcont : ContinuousOn (fun x : ℝ => Real.log (x + 1) / x ^ 3) (Set.uIcc (1 : ℝ) 2) := by
    apply ContinuousOn.div
    · apply ContinuousOn.log ((continuous_id.add continuous_const).continuousOn)
      intro x hx
      have hx' : x ∈ Set.Icc (1 : ℝ) 2 := by simpa [hub] using hx
      have hne : x + 1 ≠ 0 := by linarith [hx'.1]
      simpa [Pi.add_apply] using hne
    · exact (continuous_id.pow 3).continuousOn
    · intro x hx
      have hx' : x ∈ Set.Icc (1 : ℝ) 2 := by simpa [hub] using hx
      exact pow_ne_zero 3 (by linarith [hx'.1] : x ≠ 0)
  have hint : IntervalIntegrable (fun x : ℝ => Real.log (x + 1) / x ^ 3) volume 1 2 :=
    hcont.intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := fun x : ℝ => Real.log (x + 1) / x ^ 3)
    (fun x hx => hF x (by
      have hx' : x ∈ Set.Icc (1 : ℝ) 2 := by simpa [hub] using hx
      linarith [hx'.1]))
    hint
  rw [h]
  simp only [F, Real.log_one]
  field_simp
  ring_nf

/-- 第 5 题：三个小题结论同时成立。 -/
theorem p5 : p5_stmt := ⟨p5_1, p5_2, p5_3⟩

end

end awesome_exams.ma101a.final.y2020_fall.p5
