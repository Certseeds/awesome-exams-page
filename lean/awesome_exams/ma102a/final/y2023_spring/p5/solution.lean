module

public import awesome_exams.ma102a.final.y2023_spring.p5.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2023_spring.p5

open MeasureTheory Set
open scoped Interval

public section

/-! # 第 5 题解答 -/

private lemma integral_cos_zero :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ) = 0 := by
  rw [integral_cos]
  simp

private lemma integral_cos_cube_zero :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 3) = 0 := by
  rw [integral_cos_pow_three]
  simp

private lemma integral_cos_sin_cube_zero :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ ^ 3) = 0 := by
  have h : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ ^ 3) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 3 * Real.cos θ := by
    apply intervalIntegral.integral_congr
    intro θ _
    ring
  rw [h]
  have hpow : (3 : ℕ) = 2 * 1 + 1 := by norm_num
  rw [hpow]
  have hmain := integral_sin_pow_odd_mul_cos_pow (a := (0 : ℝ)) (b := 2 * Real.pi) 1 1
  have hmain' : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ ^ (2 * 1 + 1) * Real.cos θ) =
      ∫ u in Real.cos (2 * Real.pi)..Real.cos 0, u ^ 1 * (1 - u ^ 2) ^ 1 := by
    simpa [pow_one] using hmain
  rw [hmain']
  simp

private lemma integral_sin_sq_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2) = Real.pi := by
  rw [integral_sin_sq]
  simp

private lemma partialTheta5_apply (θ φ : ℝ) :
    partialTheta5 θ φ =
      ![-Real.sin φ * Real.sin θ, Real.sin φ * Real.cos θ, 0] := by
  funext i
  fin_cases i
  · unfold partialTheta5 spherePoint5
    change deriv (fun s : ℝ => Real.sin φ * Real.cos s) θ =
      -Real.sin φ * Real.sin θ
    rw [((Real.hasDerivAt_cos θ).const_mul (Real.sin φ)).deriv]
    ring
  · unfold partialTheta5 spherePoint5
    change deriv (fun s : ℝ => Real.sin φ * Real.sin s) θ =
      Real.sin φ * Real.cos θ
    rw [((Real.hasDerivAt_sin θ).const_mul (Real.sin φ)).deriv]
  · unfold partialTheta5 spherePoint5
    change deriv (fun _ : ℝ => Real.cos φ) θ = 0
    simp

private lemma partialPhi5_apply (θ φ : ℝ) :
    partialPhi5 θ φ =
      ![Real.cos φ * Real.cos θ, Real.cos φ * Real.sin θ, -Real.sin φ] := by
  funext i
  fin_cases i
  · unfold partialPhi5 spherePoint5
    change deriv (fun s : ℝ => Real.sin s * Real.cos θ) φ =
      Real.cos φ * Real.cos θ
    rw [((Real.hasDerivAt_sin φ).mul_const (Real.cos θ)).deriv]
  · unfold partialPhi5 spherePoint5
    change deriv (fun s : ℝ => Real.sin s * Real.sin θ) φ =
      Real.cos φ * Real.sin θ
    rw [((Real.hasDerivAt_sin φ).mul_const (Real.sin θ)).deriv]
  · unfold partialPhi5 spherePoint5
    change deriv (fun s : ℝ => Real.cos s) φ = -Real.sin φ
    rw [(Real.hasDerivAt_cos φ).deriv]

private lemma orientedAreaElement5_eq_smul (θ φ : ℝ) :
    orientedAreaElement5 θ φ = Real.sin φ • spherePoint5 θ φ := by
  rw [orientedAreaElement5, partialPhi5_apply, partialTheta5_apply, cross3]
  funext i
  fin_cases i
  · simp [spherePoint5, Pi.smul_apply, smul_eq_mul]
  · simp [spherePoint5, Pi.smul_apply, smul_eq_mul]
  · simp [spherePoint5, Pi.smul_apply, smul_eq_mul]
    linear_combination (Real.cos φ * Real.sin φ) * (Real.sin_sq_add_cos_sq θ)

private lemma fluxIntegrand5_expand (θ φ : ℝ) :
    fluxIntegrand5 θ φ =
      (Real.sin φ) ^ 4 * (Real.cos θ) ^ 3 +
        3 * (Real.sin φ) ^ 2 * Real.cos φ * Real.cos θ +
          (Real.sin φ) ^ 5 * (Real.cos θ * (Real.sin θ) ^ 3) +
            (Real.sin φ) ^ 3 * (Real.cos φ) ^ 2 * (Real.sin θ) ^ 2 := by
  unfold fluxIntegrand5
  rw [orientedAreaElement5_eq_smul]
  unfold spherePoint5 vectorField5 dot3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
  ring

private lemma inner_theta (φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), fluxIntegrand5 θ φ) =
      Real.pi * ((Real.sin φ) ^ 3 * (Real.cos φ) ^ 2) := by
  let t1 : ℝ → ℝ := fun θ => (Real.sin φ) ^ 4 * (Real.cos θ) ^ 3
  let t2 : ℝ → ℝ := fun θ => 3 * (Real.sin φ) ^ 2 * Real.cos φ * Real.cos θ
  let t3 : ℝ → ℝ := fun θ => (Real.sin φ) ^ 5 * (Real.cos θ * (Real.sin θ) ^ 3)
  let t4 : ℝ → ℝ := fun θ => (Real.sin φ) ^ 3 * (Real.cos φ) ^ 2 * (Real.sin θ) ^ 2
  have ht1 : IntervalIntegrable t1 volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have ht2 : IntervalIntegrable t2 volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have ht3 : IntervalIntegrable t3 volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have ht4 : IntervalIntegrable t4 volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have ht12 : IntervalIntegrable (fun θ => t1 θ + t2 θ) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have ht123 : IntervalIntegrable (fun θ => t1 θ + t2 θ + t3 θ) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hcongr : ∀ θ : ℝ, fluxIntegrand5 θ φ =
      t1 θ + t2 θ + t3 θ + t4 θ := by
    intro θ
    simpa [t1, t2, t3, t4, add_assoc] using fluxIntegrand5_expand θ φ
  calc
    (∫ θ in (0 : ℝ)..(2 * Real.pi), fluxIntegrand5 θ φ)
        = ∫ θ in (0 : ℝ)..(2 * Real.pi), t1 θ + t2 θ + t3 θ + t4 θ := by
          apply intervalIntegral.integral_congr
          intro θ _
          exact hcongr θ
    _ = (∫ θ in (0 : ℝ)..(2 * Real.pi), t1 θ + t2 θ + t3 θ) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), t4 θ :=
          intervalIntegral.integral_add ht123 ht4
    _ = ((∫ θ in (0 : ℝ)..(2 * Real.pi), t1 θ + t2 θ) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), t3 θ) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), t4 θ := by
          rw [intervalIntegral.integral_add ht12 ht3]
    _ = (((∫ θ in (0 : ℝ)..(2 * Real.pi), t1 θ) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), t2 θ) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), t3 θ) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), t4 θ := by
          rw [intervalIntegral.integral_add ht1 ht2]
    _ = (((Real.sin φ) ^ 4 * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 3)) +
          (3 * (Real.sin φ) ^ 2 * Real.cos φ) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ) +
          (Real.sin φ) ^ 5 *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ ^ 3) +
          ((Real.sin φ) ^ 3 * (Real.cos φ) ^ 2) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2)) := by
          simp only [t1, t2, t3, t4]
          simp_rw [intervalIntegral.integral_const_mul]
    _ = Real.pi * ((Real.sin φ) ^ 3 * (Real.cos φ) ^ 2) := by
          rw [integral_cos_cube_zero, integral_cos_zero,
            integral_cos_sin_cube_zero, integral_sin_sq_two_pi]
          ring

private lemma inner_phi :
    (∫ φ in (0 : ℝ)..(Real.pi / 2),
      Real.sin φ ^ 3 * Real.cos φ ^ 2) = 2 / 15 := by
  have hmain := integral_sin_pow_odd_mul_cos_pow (a := (0 : ℝ))
    (b := Real.pi / 2) 1 2
  have hpow : (3 : ℕ) = 2 * 1 + 1 := by norm_num
  rw [hpow]
  have hmain' : (∫ φ in (0 : ℝ)..(Real.pi / 2),
      Real.sin φ ^ (2 * 1 + 1) * Real.cos φ ^ 2) =
      ∫ u in Real.cos (Real.pi / 2)..Real.cos 0, u ^ 2 * (1 - u ^ 2) ^ 1 := by
    simpa using hmain
  rw [hmain']
  simp only [Real.cos_pi_div_two, Real.cos_zero, pow_one]
  have hcongr : ∀ u ∈ uIcc (0 : ℝ) 1, u ^ 2 * (1 - u ^ 2) = u ^ 2 - u ^ 4 := by
    intro u _
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (fun u hu =>
    hcongr u (by
      rw [uIcc_of_le (by norm_num)]
      exact ⟨le_of_lt hu.1, le_of_lt hu.2⟩))]
  rw [intervalIntegral.integral_sub]
  · rw [integral_pow, integral_pow]
    norm_num
  · apply Continuous.intervalIntegrable
    fun_prop
  · apply Continuous.intervalIntegrable
    fun_prop

theorem p5 : p5_stmt := by
  unfold p5_stmt flux5
  simp_rw [inner_theta]
  rw [intervalIntegral.integral_const_mul]
  rw [inner_phi]
  ring

end

end awesome_exams.ma102a.final.y2023_spring.p5
