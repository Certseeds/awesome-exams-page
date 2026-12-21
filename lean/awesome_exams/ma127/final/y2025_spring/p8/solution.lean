module

public import awesome_exams.ma127.final.y2025_spring.p8.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p8

open MeasureTheory Set Filter
open scoped Topology

public section

private lemma curve8_apply_0 (θ : ℝ) : curve8 θ 0 = Real.cos θ := by simp [curve8]
private lemma curve8_apply_1 (θ : ℝ) : curve8 θ 1 = 1 + Real.sin θ := by simp [curve8]
private lemma curve8_apply_2 (θ : ℝ) : curve8 θ 2 = 3 - Real.cos θ + Real.sin θ := by simp [curve8]

private lemma deriv_curve8_0 (θ : ℝ) :
    deriv (fun s : ℝ => curve8 s 0) θ = -Real.sin θ := by
  have hfun : (fun s : ℝ => curve8 s 0) = Real.cos := by
    funext s; exact curve8_apply_0 s
  rw [hfun]
  exact (Real.hasDerivAt_cos θ).deriv

private lemma deriv_curve8_1 (θ : ℝ) :
    deriv (fun s : ℝ => curve8 s 1) θ = Real.cos θ := by
  have hfun : (fun s : ℝ => curve8 s 1) = fun s => 1 + Real.sin s := by
    funext s; exact curve8_apply_1 s
  rw [hfun]
  have h : HasDerivAt (fun s : ℝ => 1 + Real.sin s) (Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).const_add 1
  exact h.deriv

private lemma deriv_curve8_2 (θ : ℝ) :
    deriv (fun s : ℝ => curve8 s 2) θ = Real.sin θ + Real.cos θ := by
  have hfun : (fun s : ℝ => curve8 s 2) = fun s => 3 - Real.cos s + Real.sin s := by
    funext s; exact curve8_apply_2 s
  rw [hfun]
  have hc : HasDerivAt (fun s : ℝ => 3 - Real.cos s) (Real.sin θ) θ := by
    have h := (Real.hasDerivAt_cos θ).const_sub 3
    convert h using 1
    ring
  have hs : HasDerivAt (fun s : ℝ => Real.sin s) (Real.cos θ) θ := Real.hasDerivAt_sin θ
  have h := hc.fun_add hs
  exact h.deriv

private lemma curve8_deriv_vec (θ : ℝ) :
    (fun i : Fin 3 => deriv (fun s : ℝ => curve8 s i) θ) =
      ![-Real.sin θ, Real.cos θ, Real.sin θ + Real.cos θ] := by
  funext i
  fin_cases i <;> simp [deriv_curve8_0, deriv_curve8_1, deriv_curve8_2]

private lemma curve8_mapsTo :
    Set.MapsTo curve8 (Set.Ico (0 : ℝ) (2 * Real.pi)) intersectionCurve8 := by
  intro θ _
  change (curve8 θ 0) ^ 2 + (curve8 θ 1) ^ 2 - 2 * curve8 θ 1 = 0 ∧
    curve8 θ 0 - curve8 θ 1 + curve8 θ 2 = 2
  constructor
  · rw [curve8_apply_0, curve8_apply_1]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  · rw [curve8_apply_0, curve8_apply_1, curve8_apply_2]
    ring

private lemma sin_neg_of_pi_lt_of_lt_two_pi {θ : ℝ}
    (h1 : Real.pi < θ) (h2 : θ < 2 * Real.pi) : Real.sin θ < 0 := by
  have hpos : 0 < Real.sin (θ - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at hpos
  linarith

private lemma curve8_injOn :
    Set.InjOn curve8 (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hcos : Real.cos θ₁ = Real.cos θ₂ := by
    have h0 := congrFun heq 0
    simpa [curve8_apply_0] using h0
  have hsin : Real.sin θ₁ = Real.sin θ₂ := by
    have h1 := congrFun heq 1
    simp only [curve8_apply_1] at h1
    linarith
  rcases le_or_gt θ₁ Real.pi with hle1 | hgt1
  · rcases le_or_gt θ₂ Real.pi with hle2 | hgt2
    · exact Real.injOn_cos ⟨hθ₁.1, hle1⟩ ⟨hθ₂.1, hle2⟩ hcos
    · have hs1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₁.1 hle1
      have hs2 : Real.sin θ₂ < 0 := sin_neg_of_pi_lt_of_lt_two_pi hgt2 hθ₂.2
      linarith
  · rcases le_or_gt θ₂ Real.pi with hle2 | hgt2
    · have hs1 : Real.sin θ₁ < 0 := sin_neg_of_pi_lt_of_lt_two_pi hgt1 hθ₁.2
      have hs2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₂.1 hle2
      linarith
    · have hcos' : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
        rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos]
      have hsub := Real.injOn_cos
        ⟨by linarith [hθ₁.2], by linarith⟩
        ⟨by linarith [hθ₂.2], by linarith⟩ hcos'
      linarith

private lemma curve8_eq_of_cos_sin {θ : ℝ} {p : P3}
    (hp2 : p 0 - p 1 + p 2 = 2)
    (hcos : Real.cos θ = p 0) (hsin : Real.sin θ = p 1 - 1) :
    curve8 θ = p := by
  funext i
  fin_cases i
  · change curve8 θ 0 = p 0
    rw [curve8_apply_0, hcos]
  · change curve8 θ 1 = p 1
    rw [curve8_apply_1, hsin]
    ring
  · change curve8 θ 2 = p 2
    rw [curve8_apply_2, hcos, hsin]
    linarith

private lemma curve8_surjOn :
    Set.SurjOn curve8 (Set.Ico (0 : ℝ) (2 * Real.pi)) intersectionCurve8 := by
  intro p hp
  rcases hp with ⟨hp1, hp2⟩
  set x : ℝ := p 0
  set y : ℝ := p 1 - 1
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    dsimp [x, y]
    nlinarith
  have hx1 : -1 ≤ x := by nlinarith
  have hx2 : x ≤ 1 := by nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have harc_ge : 0 ≤ Real.arccos x := Real.arccos_nonneg x
  have harc_le : Real.arccos x ≤ Real.pi := Real.arccos_le_pi x
  have hcos_arc : Real.cos (Real.arccos x) = x := Real.cos_arccos hx1 hx2
  have hsin_arc : Real.sin (Real.arccos x) = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  have h1mx : 1 - x ^ 2 = y ^ 2 := by linarith
  rcases le_or_gt 0 y with hy | hy
  · refine ⟨Real.arccos x, ⟨harc_ge, by linarith⟩, ?_⟩
    have hsin_eq : Real.sin (Real.arccos x) = y := by
      rw [hsin_arc, h1mx, Real.sqrt_sq hy]
    exact curve8_eq_of_cos_sin hp2 hcos_arc hsin_eq
  · have harc_pos : 0 < Real.arccos x := by
      rcases lt_or_eq_of_le harc_ge with hlt | heq0
      · exact hlt
      · exfalso
        have hx_eq : x = 1 := by
          rw [← hcos_arc, ← heq0, Real.cos_zero]
        nlinarith
    refine ⟨2 * Real.pi - Real.arccos x, ⟨by linarith, by linarith⟩, ?_⟩
    have hcos_sub : Real.cos (2 * Real.pi - Real.arccos x) = x := by
      rw [Real.cos_two_pi_sub, hcos_arc]
    have hsin_sub : Real.sin (2 * Real.pi - Real.arccos x) = y := by
      rw [Real.sin_two_pi_sub, hsin_arc, h1mx]
      have hsq : y ^ 2 = (-y) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by linarith)]
      ring
    exact curve8_eq_of_cos_sin hp2 hcos_sub hsin_sub

private lemma curve8_bijOn :
    Set.BijOn curve8 (Set.Ico (0 : ℝ) (2 * Real.pi)) intersectionCurve8 :=
  ⟨curve8_mapsTo, curve8_injOn, curve8_surjOn⟩

private lemma curve8_ccw_orient (θ : ℝ) :
    0 < curve8 θ 0 * deriv (fun t => curve8 t 1) θ -
      (curve8 θ 1 - 1) * deriv (fun t => curve8 t 0) θ := by
  rw [curve8_apply_0, curve8_apply_1, deriv_curve8_0, deriv_curve8_1]
  nlinarith [Real.cos_sq_add_sin_sq θ]

private noncomputable def integrand8 (θ : ℝ) : ℝ :=
  dot3 (vecF8 (curve8 θ)) (fun i : Fin 3 => deriv (fun s : ℝ => curve8 s i) θ)

private noncomputable def termA8 (θ : ℝ) : ℝ :=
  -Real.sin θ * (Real.sin (Real.cos θ) / (1 + Real.cos θ ^ 2))

private noncomputable def termB8 (θ : ℝ) : ℝ :=
  Real.cos θ * Real.exp ((1 + Real.sin θ) ^ 2)

private noncomputable def termC8 (θ : ℝ) : ℝ :=
  (Real.sin θ + Real.cos θ) *
    Real.log (1 + 2 * (3 - Real.cos θ + Real.sin θ) ^ 2)

private noncomputable def termR8 (θ : ℝ) : ℝ :=
  3 * Real.cos θ ^ 2 - 4 * Real.cos θ - Real.sin θ * Real.cos θ

private lemma integrand8_decomp (θ : ℝ) :
    integrand8 θ = termA8 θ + termB8 θ + termC8 θ + termR8 θ := by
  unfold integrand8 dot3
  rw [Fin.sum_univ_three, curve8_deriv_vec]
  simp only [vecF8, curve8_apply_0, curve8_apply_1, curve8_apply_2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  unfold termA8 termB8 termC8 termR8
  ring

private lemma hasDerivAt_antideriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, f u) (f t) t := by
  have hint : IntervalIntegrable f volume (0 : ℝ) t := hf.intervalIntegrable 0 t
  have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume :=
    hf.stronglyMeasurableAtFilter volume (𝓝 t)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hf.continuousAt

private noncomputable def fA8 (u : ℝ) : ℝ :=
  Real.sin u / (1 + u ^ 2)

private noncomputable def FA8 (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, fA8 u

private lemma continuous_fA8 : Continuous fA8 := by
  unfold fA8
  have hnum : Continuous fun u : ℝ => Real.sin u := Real.continuous_sin
  have hden : Continuous fun u : ℝ => 1 + u ^ 2 := by fun_prop
  have hne : ∀ u : ℝ, 1 + u ^ 2 ≠ 0 := fun u => by positivity
  exact hnum.div hden hne

private noncomputable def fB8 (u : ℝ) : ℝ :=
  Real.exp (u ^ 2)

private noncomputable def FB8 (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, fB8 u

private lemma continuous_fB8 : Continuous fB8 := by
  unfold fB8
  fun_prop

private noncomputable def fC8 (u : ℝ) : ℝ :=
  Real.log (1 + 2 * u ^ 2)

private noncomputable def FC8 (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, fC8 u

private lemma continuous_fC8 : Continuous fC8 := by
  unfold fC8
  have harg : Continuous fun u : ℝ => 1 + 2 * u ^ 2 := by fun_prop
  have hne : ∀ u : ℝ, 1 + 2 * u ^ 2 ≠ 0 := fun u => by positivity
  exact harg.log hne

private noncomputable def GR8 (θ : ℝ) : ℝ :=
  3 * (θ / 2 + Real.sin (2 * θ) / 4) - 4 * Real.sin θ + (Real.cos θ) ^ 2 / 2

private lemma hasDerivAt_GR8 (θ : ℝ) : HasDerivAt GR8 (termR8 θ) θ := by
  unfold GR8 termR8
  have hhalf : HasDerivAt (fun θ : ℝ => θ / 2 + Real.sin (2 * θ) / 4)
      (1 / 2 + Real.cos (2 * θ) / 2) θ := by
    have hl : HasDerivAt (fun θ : ℝ => θ / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const 2
    have hsin2 : HasDerivAt (fun θ : ℝ => Real.sin (2 * θ)) (2 * Real.cos (2 * θ)) θ := by
      have hlin : HasDerivAt (fun θ : ℝ => 2 * θ) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul 2
      have h := (Real.hasDerivAt_sin (2 * θ)).comp θ hlin
      have h' : HasDerivAt (fun θ : ℝ => Real.sin (2 * θ)) (Real.cos (2 * θ) * 2) θ := by
        simpa [Function.comp_def] using h
      exact h'.congr_deriv (by ring)
    have hsin2div : HasDerivAt (fun θ : ℝ => Real.sin (2 * θ) / 4) (2 * Real.cos (2 * θ) / 4) θ :=
      hsin2.div_const 4
    have h := hl.fun_add hsin2div
    convert h using 1
    ring
  have hfirst : HasDerivAt (fun θ : ℝ => 3 * (θ / 2 + Real.sin (2 * θ) / 4))
      (3 * (1 / 2 + Real.cos (2 * θ) / 2)) θ := hhalf.const_mul 3
  have hsecond : HasDerivAt (fun θ : ℝ => 4 * Real.sin θ) (4 * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul 4
  have hcos2 : HasDerivAt (fun θ : ℝ => (Real.cos θ) ^ 2 / 2)
      (2 * Real.cos θ * (-Real.sin θ) / 2) θ := by
    have h := (Real.hasDerivAt_cos θ).pow 2
    have hdiv := h.div_const 2
    convert hdiv using 1
    ring
  have h := (hfirst.fun_sub hsecond).fun_add hcos2
  have h' : HasDerivAt (fun θ : ℝ => 3 * (θ / 2 + Real.sin (2 * θ) / 4) -
      4 * Real.sin θ + (Real.cos θ) ^ 2 / 2)
      (3 * (1 / 2 + Real.cos (2 * θ) / 2) - 4 * Real.cos θ +
        2 * Real.cos θ * (-Real.sin θ) / 2) θ := h
  refine h'.congr_deriv ?_
  rw [Real.cos_two_mul]
  ring

private lemma hasDerivAt_y8 (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => 1 + Real.sin θ) (Real.cos θ) θ := by
  simpa using (Real.hasDerivAt_sin θ).const_add 1

private lemma hasDerivAt_z8 (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => 3 - Real.cos θ + Real.sin θ)
      (Real.sin θ + Real.cos θ) θ := by
  have hc : HasDerivAt (fun θ : ℝ => 3 - Real.cos θ) (Real.sin θ) θ := by
    have h := (Real.hasDerivAt_cos θ).const_sub 3
    convert h using 1
    ring
  have hs : HasDerivAt (fun θ : ℝ => Real.sin θ) (Real.cos θ) θ := Real.hasDerivAt_sin θ
  have h := hc.fun_add hs
  convert h using 1

private noncomputable def H8 (θ : ℝ) : ℝ :=
  FA8 (Real.cos θ) + FB8 (1 + Real.sin θ) +
    FC8 (3 - Real.cos θ + Real.sin θ) + GR8 θ

set_option maxHeartbeats 1000000 in
-- Composing interval antiderivatives needs extra definitional unfolding.
private lemma hasDerivAt_H8 (θ : ℝ) : HasDerivAt H8 (integrand8 θ) θ := by
  have hA : HasDerivAt (fun θ : ℝ => FA8 (Real.cos θ)) (termA8 θ) θ := by
    have hFA : HasDerivAt FA8 (fA8 (Real.cos θ)) (Real.cos θ) :=
      hasDerivAt_antideriv continuous_fA8 (Real.cos θ)
    have hcomp := hFA.comp θ (Real.hasDerivAt_cos θ)
    have hfun : HasDerivAt (fun θ : ℝ => FA8 (Real.cos θ))
        (fA8 (Real.cos θ) * -Real.sin θ) θ := by
      simpa [Function.comp_def] using hcomp
    exact hfun.congr_deriv (by unfold termA8 fA8; ring)
  have hB : HasDerivAt (fun θ : ℝ => FB8 (1 + Real.sin θ)) (termB8 θ) θ := by
    have hFB : HasDerivAt FB8 (fB8 (1 + Real.sin θ)) (1 + Real.sin θ) :=
      hasDerivAt_antideriv continuous_fB8 (1 + Real.sin θ)
    have hcomp := hFB.comp θ (hasDerivAt_y8 θ)
    have hfun : HasDerivAt (fun θ : ℝ => FB8 (1 + Real.sin θ))
        (fB8 (1 + Real.sin θ) * Real.cos θ) θ := by
      simpa [Function.comp_def] using hcomp
    exact hfun.congr_deriv (by unfold termB8 fB8; ring)
  have hC : HasDerivAt (fun θ : ℝ => FC8 (3 - Real.cos θ + Real.sin θ)) (termC8 θ) θ := by
    have hFC : HasDerivAt FC8 (fC8 (3 - Real.cos θ + Real.sin θ))
        (3 - Real.cos θ + Real.sin θ) :=
      hasDerivAt_antideriv continuous_fC8 (3 - Real.cos θ + Real.sin θ)
    have hcomp := hFC.comp θ (hasDerivAt_z8 θ)
    have hfun : HasDerivAt (fun θ : ℝ => FC8 (3 - Real.cos θ + Real.sin θ))
        (fC8 (3 - Real.cos θ + Real.sin θ) * (Real.sin θ + Real.cos θ)) θ := by
      simpa [Function.comp_def] using hcomp
    exact hfun.congr_deriv (by unfold termC8 fC8; ring)
  have hR := hasDerivAt_GR8 θ
  have hsum := ((hA.fun_add hB).fun_add hC).fun_add hR
  have hfun : (fun θ : ℝ => FA8 (Real.cos θ) + FB8 (1 + Real.sin θ) +
      FC8 (3 - Real.cos θ + Real.sin θ) + GR8 θ) = H8 := by
    funext s
    rfl
  have hderiv_eq : termA8 θ + termB8 θ + termC8 θ + termR8 θ = integrand8 θ :=
    (integrand8_decomp θ).symm
  rw [hfun, hderiv_eq] at hsum
  exact hsum

private lemma continuous_termA8 : Continuous termA8 := by
  have hcomp : Continuous fun θ : ℝ => fA8 (Real.cos θ) :=
    continuous_fA8.comp Real.continuous_cos
  have hsin : Continuous fun θ : ℝ => Real.sin θ := Real.continuous_sin
  have h : Continuous fun θ : ℝ => fA8 (Real.cos θ) * (-Real.sin θ) :=
    hcomp.mul hsin.neg
  convert h using 1
  funext θ
  unfold termA8 fA8
  ring

private lemma continuous_termB8 : Continuous termB8 := by
  have harg : Continuous fun θ : ℝ => 1 + Real.sin θ :=
    continuous_const.add Real.continuous_sin
  have hcomp : Continuous fun θ : ℝ => fB8 (1 + Real.sin θ) :=
    continuous_fB8.comp harg
  have hcos : Continuous fun θ : ℝ => Real.cos θ := Real.continuous_cos
  have h : Continuous fun θ : ℝ => fB8 (1 + Real.sin θ) * Real.cos θ := hcomp.mul hcos
  convert h using 1
  funext θ
  unfold termB8 fB8
  ring

private lemma continuous_termC8 : Continuous termC8 := by
  have hz : Continuous fun θ : ℝ => 3 - Real.cos θ + Real.sin θ := by fun_prop
  have hcomp : Continuous fun θ : ℝ => fC8 (3 - Real.cos θ + Real.sin θ) :=
    continuous_fC8.comp hz
  have hdz : Continuous fun θ : ℝ => Real.sin θ + Real.cos θ := by fun_prop
  have h : Continuous fun θ : ℝ =>
      fC8 (3 - Real.cos θ + Real.sin θ) * (Real.sin θ + Real.cos θ) :=
    hcomp.mul hdz
  convert h using 1
  funext θ
  unfold termC8 fC8
  ring

private lemma continuous_termR8 : Continuous termR8 := by
  unfold termR8
  fun_prop

private lemma continuous_integrand8 : Continuous integrand8 := by
  have hfun : integrand8 = fun θ : ℝ =>
      termA8 θ + termB8 θ + termC8 θ + termR8 θ := by
    funext θ
    exact integrand8_decomp θ
  rw [hfun]
  exact ((continuous_termA8.add continuous_termB8).add continuous_termC8).add continuous_termR8

private lemma GR8_two_pi_sub_zero : GR8 (2 * Real.pi) - GR8 0 = 3 * Real.pi := by
  unfold GR8
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have hrew : 2 * (2 * Real.pi) = (0 : ℝ) + (2 : ℕ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [hrew, Real.sin_add_nat_mul_two_pi]
    simp
  rw [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero, hsin4]
  norm_num

theorem p8 : p8_stmt := by
  refine ⟨curve8_bijOn, curve8_ccw_orient, ?_⟩
  unfold lineIntegral8
  have hint : IntervalIntegrable integrand8 volume (0 : ℝ) (2 * Real.pi) :=
    continuous_integrand8.intervalIntegrable 0 _
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := H8) (f' := integrand8) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (fun θ _ => hasDerivAt_H8 θ) hint
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), integrand8 θ) = 3 * Real.pi
  rw [hInt]
  have hHsub : H8 (2 * Real.pi) - H8 0 = GR8 (2 * Real.pi) - GR8 0 := by
    unfold H8
    rw [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    ring
  rw [hHsub, GR8_two_pi_sub_zero]

end

end awesome_exams.ma127.final.y2025_spring.p8
