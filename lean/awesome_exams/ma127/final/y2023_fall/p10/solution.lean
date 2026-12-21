module

public import awesome_exams.ma127.final.y2023_fall.p10.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_fall.p10

open MeasureTheory
open scoped Interval

public section

private lemma unitRoot10_sq : unitRoot10 ^ 2 = 1 / 2 := by
  unfold unitRoot10
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma unitRoot10_pos : 0 < unitRoot10 := by
  unfold unitRoot10
  positivity

private lemma unitRoot10_nonneg : 0 ≤ unitRoot10 :=
  unitRoot10_pos.le

private lemma curve10_apply_0 (θ : ℝ) :
    curve10 θ 0 = unitRoot10 * Real.cos θ := by
  simp [curve10]

private lemma curve10_apply_1 (θ : ℝ) :
    curve10 θ 1 = unitRoot10 * Real.sin θ := by
  simp [curve10]

private lemma curve10_apply_2 (θ : ℝ) :
    curve10 θ 2 = unitRoot10 := by
  simp [curve10]

private lemma vecF10_apply_0 (p : P3) :
    vecF10 p 0 = p 1 * p 2 ^ 2 := by
  simp [vecF10]

private lemma vecF10_apply_1 (p : P3) :
    vecF10 p 1 = 2 * p 0 * p 2 ^ 2 := by
  simp [vecF10]

private lemma vecF10_apply_2 (p : P3) :
    vecF10 p 2 = p 0 * p 1 * p 2 := by
  simp [vecF10]

private lemma curve10_sphere (θ : ℝ) :
    curve10 θ 0 ^ 2 + curve10 θ 1 ^ 2 + curve10 θ 2 ^ 2 = 1 := by
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  rw [curve10_apply_0, curve10_apply_1, curve10_apply_2]
  nlinarith [htrig, unitRoot10_sq]

private lemma curve10_cone (θ : ℝ) :
    curve10 θ 2 = Real.sqrt (curve10 θ 0 ^ 2 + curve10 θ 1 ^ 2) := by
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hsum : (unitRoot10 * Real.cos θ) ^ 2 + (unitRoot10 * Real.sin θ) ^ 2 =
      unitRoot10 ^ 2 := by
    nlinarith [htrig, unitRoot10_sq]
  rw [curve10_apply_2, curve10_apply_0, curve10_apply_1, hsum,
    Real.sqrt_sq unitRoot10_nonneg]

private lemma curve10_deriv_0 (θ : ℝ) :
    deriv (fun s : ℝ => curve10 s 0) θ = -unitRoot10 * Real.sin θ := by
  have hfun : (fun s : ℝ => curve10 s 0) = fun s : ℝ => unitRoot10 * Real.cos s := by
    funext s
    simp [curve10]
  rw [hfun]
  have h := (Real.hasDerivAt_cos θ).const_mul unitRoot10
  rw [h.deriv]
  ring

private lemma curve10_deriv_1 (θ : ℝ) :
    deriv (fun s : ℝ => curve10 s 1) θ = unitRoot10 * Real.cos θ := by
  have hfun : (fun s : ℝ => curve10 s 1) = fun s : ℝ => unitRoot10 * Real.sin s := by
    funext s
    simp [curve10]
  rw [hfun]
  have h := (Real.hasDerivAt_sin θ).const_mul unitRoot10
  exact h.deriv

private lemma curve10_deriv_2 (θ : ℝ) :
    deriv (fun s : ℝ => curve10 s 2) θ = 0 := by
  have hfun : (fun s : ℝ => curve10 s 2) = fun _ : ℝ => unitRoot10 := by
    funext s
    simp [curve10]
  rw [hfun]
  simp

private lemma circulation_integrand (θ : ℝ) :
    dot3 (vecF10 (curve10 θ))
        (fun i : Fin 3 => deriv (fun s : ℝ => curve10 s i) θ) =
      unitRoot10 ^ 4 * (2 * Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
  simp only [dot3, Fin.sum_univ_three]
  rw [vecF10_apply_0, vecF10_apply_1, vecF10_apply_2,
    curve10_deriv_0 θ, curve10_deriv_1 θ, curve10_deriv_2 θ,
    curve10_apply_0 θ, curve10_apply_1 θ, curve10_apply_2 θ]
  ring_nf

private lemma integral_cos_sq_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) = Real.pi := by
  rw [integral_cos_sq]
  simp [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]

private lemma integral_sin_sq_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2) = Real.pi := by
  rw [integral_sin_sq]
  simp [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]

private lemma circulation_value : circulation10 = Real.pi / 4 := by
  unfold circulation10
  have hcongr : (fun θ : ℝ => dot3 (vecF10 (curve10 θ))
        (fun i : Fin 3 => deriv (fun s : ℝ => curve10 s i) θ)) =
      fun θ : ℝ => unitRoot10 ^ 4 * (2 * Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
    funext θ
    exact circulation_integrand θ
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hI2 : IntervalIntegrable
      (fun θ : ℝ => 2 * Real.cos θ ^ 2) volume (0 : ℝ) (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hI1 : IntervalIntegrable
      (fun θ : ℝ => Real.sin θ ^ 2) volume (0 : ℝ) (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have htrig : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      2 * Real.cos θ ^ 2 - Real.sin θ ^ 2) = Real.pi := by
    rw [intervalIntegral.integral_sub hI2 hI1,
      intervalIntegral.integral_const_mul,
      integral_cos_sq_two_pi, integral_sin_sq_two_pi]
    ring
  rw [htrig]
  have hR4 : unitRoot10 ^ 4 = 1 / 4 := by
    rw [show unitRoot10 ^ 4 = (unitRoot10 ^ 2) ^ 2 by ring, unitRoot10_sq]
    norm_num
  rw [hR4]
  ring

private lemma curve10_mapsTo :
    Set.MapsTo curve10 (Set.Ico (0 : ℝ) (2 * Real.pi)) intersectionCurve10 :=
  fun θ _ => ⟨curve10_sphere θ, curve10_cone θ⟩

private lemma curve10_injOn :
    Set.InjOn curve10 (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hEq
  have h0 : unitRoot10 * Real.cos θ₁ = unitRoot10 * Real.cos θ₂ := by
    have := congrArg (fun p : P3 => p 0) hEq
    simpa [curve10_apply_0] using this
  have h1 : unitRoot10 * Real.sin θ₁ = unitRoot10 * Real.sin θ₂ := by
    have := congrArg (fun p : P3 => p 1) hEq
    simpa [curve10_apply_1] using this
  have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ unitRoot10_pos.ne' h0
  have hsin : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ unitRoot10_pos.ne' h1
  by_cases hle₁ : θ₁ ≤ Real.pi <;> by_cases hle₂ : θ₂ ≤ Real.pi
  · exact Real.injOn_cos ⟨hθ₁.1, hle₁⟩ ⟨hθ₂.1, hle₂⟩ hcos
  · push Not at hle₂
    have hsin1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₁.1 hle₁
    have hsin2 : Real.sin θ₂ < 0 := by
      have hpos : 0 < Real.sin (2 * Real.pi - θ₂) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₂.2]) (by linarith)
      rw [Real.sin_two_pi_sub] at hpos
      linarith
    linarith
  · push Not at hle₁
    have hsin2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₂.1 hle₂
    have hsin1 : Real.sin θ₁ < 0 := by
      have hpos : 0 < Real.sin (2 * Real.pi - θ₁) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₁.2]) (by linarith)
      rw [Real.sin_two_pi_sub] at hpos
      linarith
    linarith
  · push Not at hle₁ hle₂
    have hcos' : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos]
    have hsub : 2 * Real.pi - θ₁ = 2 * Real.pi - θ₂ :=
      Real.injOn_cos ⟨by linarith [hθ₁.2], by linarith⟩
        ⟨by linarith [hθ₂.2], by linarith⟩ hcos'
    linarith

private lemma curve10_surjOn :
    Set.SurjOn curve10 (Set.Ico (0 : ℝ) (2 * Real.pi)) intersectionCurve10 := by
  intro p hp
  rcases hp with ⟨hp1, hp2⟩
  have hp2_nonneg : 0 ≤ p 2 := by
    rw [hp2]
    exact Real.sqrt_nonneg _
  have hp2_sq : p 2 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [hp2, Real.sq_sqrt (by positivity)]
  have hp2_eq : p 2 = unitRoot10 := by
    have hsq : p 2 ^ 2 = unitRoot10 ^ 2 := by nlinarith [hp1, hp2_sq, unitRoot10_sq]
    nlinarith [sq_nonneg (p 2 - unitRoot10), unitRoot10_nonneg]
  set c : ℝ := p 0 / unitRoot10
  set s : ℝ := p 1 / unitRoot10
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hne : unitRoot10 ≠ 0 := unitRoot10_pos.ne'
    dsimp [c, s]
    field_simp [hne]
    nlinarith [hp1, hp2_sq, unitRoot10_sq]
  have hc_lo : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc_hi : c ≤ 1 := by nlinarith [sq_nonneg s]
  set α : ℝ := Real.arccos c
  have hα0 : 0 ≤ α := Real.arccos_nonneg c
  have hαpi : α ≤ Real.pi := Real.arccos_le_pi c
  have hcosα : Real.cos α = c := Real.cos_arccos hc_lo hc_hi
  have hsinα_nonneg : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαpi
  have hsinα_sq : Real.sin α ^ 2 = s ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq α
    nlinarith [htrig, hcosα, hcs]
  have hne : unitRoot10 ≠ 0 := unitRoot10_pos.ne'
  by_cases hs : 0 ≤ s
  · have hsinα : Real.sin α = s := by nlinarith [sq_nonneg (Real.sin α - s)]
    refine ⟨α, ⟨hα0, by linarith [Real.pi_pos]⟩, ?_⟩
    funext i
    fin_cases i
    · simpa [curve10, hcosα, c] using mul_div_cancel₀ (p 0) hne
    · simpa [curve10, hsinα, s] using mul_div_cancel₀ (p 1) hne
    · simpa [curve10] using hp2_eq.symm
  · push Not at hs
    have hsinα : Real.sin α = -s := by nlinarith [sq_nonneg (Real.sin α + s)]
    have hα_pos : 0 < α := by
      rcases lt_or_eq_of_le hα0 with h | h
      · exact h
      · exfalso
        have : Real.sin α = 0 := by rw [← h, Real.sin_zero]
        linarith
    refine ⟨2 * Real.pi - α, ⟨by linarith [Real.pi_pos], by linarith⟩, ?_⟩
    funext i
    fin_cases i
    · simpa [curve10, Real.cos_two_pi_sub, hcosα, c] using mul_div_cancel₀ (p 0) hne
    · simpa [curve10, Real.sin_two_pi_sub, hsinα, s] using mul_div_cancel₀ (p 1) hne
    · simpa [curve10] using hp2_eq.symm

private lemma curve10_bijOn :
    Set.BijOn curve10 (Set.Ico (0 : ℝ) (2 * Real.pi)) intersectionCurve10 :=
  ⟨curve10_mapsTo, curve10_injOn, curve10_surjOn⟩

private lemma curve10_ccw (θ : ℝ) :
    0 < curve10 θ 0 * deriv (fun t => curve10 t 1) θ -
      curve10 θ 1 * deriv (fun t => curve10 t 0) θ := by
  rw [curve10_apply_0, curve10_apply_1, curve10_deriv_0, curve10_deriv_1]
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  nlinarith [htrig, unitRoot10_sq]

theorem p10 : p10_stmt := by
  unfold p10_stmt
  exact ⟨curve10_bijOn, curve10_ccw, circulation_value⟩

end

end awesome_exams.ma127.final.y2023_fall.p10
