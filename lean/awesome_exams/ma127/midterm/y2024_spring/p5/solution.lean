module

public import awesome_exams.ma127.midterm.y2024_spring.p5.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p5

open MeasureTheory
open scoped Interval

@[expose] public section

private lemma sqrt_r5_sq_add_sin_sq (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    Real.sqrt ((r5 θ) ^ 2 + (Real.sin θ) ^ 2) = 2 * Real.sin (θ / 2) := by
  have hsin_sq : (Real.sin (θ / 2)) ^ 2 = 1 / 2 - Real.cos θ / 2 := by
    have h := Real.sin_sq_eq_half_sub (θ / 2)
    have harg : 2 * (θ / 2) = θ := by ring
    rwa [harg] at h
  have hpyth := Real.sin_sq_add_cos_sq θ
  have hsq : (r5 θ) ^ 2 + (Real.sin θ) ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    unfold r5
    nlinarith
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [hsq]
  exact Real.sqrt_sq (by positivity)

private lemma integrand_eq (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    2 * Real.pi * (r5 θ * Real.sin θ) *
        Real.sqrt ((r5 θ) ^ 2 + (Real.sin θ) ^ 2) =
      16 * Real.pi * (Real.sin (θ / 2)) ^ 4 * Real.cos (θ / 2) := by
  have hsqrt := sqrt_r5_sq_add_sin_sq θ hθ0 hθπ
  have hcos : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub (θ / 2)
    have harg : 2 * (θ / 2) = θ := by ring
    rw [harg] at h
    linarith
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    have harg : 2 * (θ / 2) = θ := by ring
    rwa [harg] at h
  rw [hsqrt]
  unfold r5
  rw [hcos, hsin]
  ring

private noncomputable def H5 (θ : ℝ) : ℝ :=
  32 * Real.pi / 5 * (Real.sin (θ / 2)) ^ 5

private lemma hasDerivAt_H5 (θ : ℝ) :
    HasDerivAt H5
      (16 * Real.pi * (Real.sin (θ / 2)) ^ 4 * Real.cos (θ / 2)) θ := by
  have harg : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have hsin0 : HasDerivAt Real.sin (Real.cos (θ / 2)) (θ / 2) :=
    Real.hasDerivAt_sin (θ / 2)
  have hcomp := HasDerivAt.comp (x := θ) hsin0 harg
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (s / 2))
      (Real.cos (θ / 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using hcomp
  have hpow0 := hsin.pow 5
  have hpow : HasDerivAt (fun s : ℝ => (Real.sin (s / 2)) ^ 5)
      (5 * (Real.sin (θ / 2)) ^ 4 * (Real.cos (θ / 2) * (1 / 2))) θ := by
    convert hpow0 using 1
  have hmul := hpow.const_mul (32 * Real.pi / 5)
  unfold H5
  convert hmul using 1
  ring

theorem p5 : p5_stmt := by
  unfold p5_stmt
  have hcongr :
      (∫ θ in (0 : ℝ)..Real.pi,
        2 * Real.pi * (r5 θ * Real.sin θ) *
          Real.sqrt ((r5 θ) ^ 2 + (Real.sin θ) ^ 2)) =
      ∫ θ in (0 : ℝ)..Real.pi,
        16 * Real.pi * (Real.sin (θ / 2)) ^ 4 * Real.cos (θ / 2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by positivity : (0 : ℝ) ≤ Real.pi)
    intro θ hθ
    exact integrand_eq θ hθ.1 hθ.2
  rw [hcongr]
  have hcont : Continuous (fun θ : ℝ =>
      16 * Real.pi * (Real.sin (θ / 2)) ^ 4 * Real.cos (θ / 2)) := by fun_prop
  have hint : IntervalIntegrable
      (fun θ : ℝ => 16 * Real.pi * (Real.sin (θ / 2)) ^ 4 * Real.cos (θ / 2))
      volume 0 Real.pi := hcont.intervalIntegrable 0 Real.pi
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt H5
        (16 * Real.pi * (Real.sin (θ / 2)) ^ 4 * Real.cos (θ / 2)) θ :=
    fun θ _ => hasDerivAt_H5 θ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hHpi : H5 Real.pi = 32 * Real.pi / 5 := by
    unfold H5
    rw [Real.sin_pi_div_two]
    norm_num
  have hH0 : H5 0 = 0 := by
    unfold H5
    simp
  rw [hftc, hHpi, hH0]
  ring

end

end awesome_exams.ma127.midterm.y2024_spring.p5
