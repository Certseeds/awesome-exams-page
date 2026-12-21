module

public import awesome_exams.ma127.final.y2019_spring.p11.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p11

open MeasureTheory Filter Set
open scoped Topology Interval

public section

private lemma deriv_spherePoint_theta_0 (θ φ : ℝ) :
    deriv (fun s : ℝ => spherePoint11 s φ 0) θ =
      -4 * Real.sin φ * Real.sin θ := by
  have h : HasDerivAt (fun s : ℝ => 4 * Real.sin φ * Real.cos s)
      (4 * Real.sin φ * -Real.sin θ) θ :=
    (Real.hasDerivAt_cos θ).const_mul (4 * Real.sin φ)
  have hfun : (fun s : ℝ => spherePoint11 s φ 0) =
      fun s : ℝ => 4 * Real.sin φ * Real.cos s := by
    funext s
    simp [spherePoint11]
  rw [hfun, h.deriv]
  ring

private lemma deriv_spherePoint_theta_1 (θ φ : ℝ) :
    deriv (fun s : ℝ => spherePoint11 s φ 1) θ =
      4 * Real.sin φ * Real.cos θ := by
  have h : HasDerivAt (fun s : ℝ => 4 * Real.sin φ * Real.sin s)
      (4 * Real.sin φ * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (4 * Real.sin φ)
  have hfun : (fun s : ℝ => spherePoint11 s φ 1) =
      fun s : ℝ => 4 * Real.sin φ * Real.sin s := by
    funext s
    simp [spherePoint11]
  rw [hfun, h.deriv]

private lemma deriv_spherePoint_theta_2 (θ φ : ℝ) :
    deriv (fun s : ℝ => spherePoint11 s φ 2) θ = 0 := by
  have hfun : (fun s : ℝ => spherePoint11 s φ 2) = fun _ : ℝ => 4 * Real.cos φ := by
    funext s
    simp [spherePoint11]
  rw [hfun]
  simp

private lemma partialTheta11_apply (θ φ : ℝ) :
    partialTheta11 θ φ =
      ![-4 * Real.sin φ * Real.sin θ, 4 * Real.sin φ * Real.cos θ, 0] := by
  funext i
  fin_cases i
  · simpa [partialTheta11] using deriv_spherePoint_theta_0 θ φ
  · simpa [partialTheta11] using deriv_spherePoint_theta_1 θ φ
  · simpa [partialTheta11] using deriv_spherePoint_theta_2 θ φ

private lemma deriv_spherePoint_phi_0 (θ φ : ℝ) :
    deriv (fun s : ℝ => spherePoint11 θ s 0) φ =
      4 * Real.cos φ * Real.cos θ := by
  have hbase : HasDerivAt (fun s : ℝ => (4 * Real.cos θ) * Real.sin s)
      ((4 * Real.cos θ) * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul (4 * Real.cos θ)
  have hfun : (fun s : ℝ => (4 * Real.cos θ) * Real.sin s) =
      fun s : ℝ => 4 * Real.sin s * Real.cos θ := by
    funext s
    ring
  rw [hfun] at hbase
  have hfun2 : (fun s : ℝ => spherePoint11 θ s 0) =
      fun s : ℝ => 4 * Real.sin s * Real.cos θ := by
    funext s
    simp [spherePoint11]
  rw [hfun2, hbase.deriv]
  ring

private lemma deriv_spherePoint_phi_1 (θ φ : ℝ) :
    deriv (fun s : ℝ => spherePoint11 θ s 1) φ =
      4 * Real.cos φ * Real.sin θ := by
  have hbase : HasDerivAt (fun s : ℝ => (4 * Real.sin θ) * Real.sin s)
      ((4 * Real.sin θ) * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul (4 * Real.sin θ)
  have hfun : (fun s : ℝ => (4 * Real.sin θ) * Real.sin s) =
      fun s : ℝ => 4 * Real.sin s * Real.sin θ := by
    funext s
    ring
  rw [hfun] at hbase
  have hfun2 : (fun s : ℝ => spherePoint11 θ s 1) =
      fun s : ℝ => 4 * Real.sin s * Real.sin θ := by
    funext s
    simp [spherePoint11]
  rw [hfun2, hbase.deriv]
  ring

private lemma deriv_spherePoint_phi_2 (θ φ : ℝ) :
    deriv (fun s : ℝ => spherePoint11 θ s 2) φ = -4 * Real.sin φ := by
  have h : HasDerivAt (fun s : ℝ => 4 * Real.cos s) (4 * -Real.sin φ) φ :=
    (Real.hasDerivAt_cos φ).const_mul 4
  have hfun : (fun s : ℝ => spherePoint11 θ s 2) =
      fun s : ℝ => 4 * Real.cos s := by
    funext s
    simp [spherePoint11]
  rw [hfun, h.deriv]
  ring

private lemma partialPhi11_apply (θ φ : ℝ) :
    partialPhi11 θ φ =
      ![4 * Real.cos φ * Real.cos θ, 4 * Real.cos φ * Real.sin θ,
        -4 * Real.sin φ] := by
  funext i
  fin_cases i
  · simpa [partialPhi11] using deriv_spherePoint_phi_0 θ φ
  · simpa [partialPhi11] using deriv_spherePoint_phi_1 θ φ
  · simpa [partialPhi11] using deriv_spherePoint_phi_2 θ φ

private lemma partialDeriv11_P11_zero (i : Fin 3) (p : Point3) :
    partialDeriv11 P11 i p = 0 := by
  have h : HasFDerivAt P11 (0 : Point3 →L[ℝ] ℝ) p := by
    unfold P11
    exact hasFDerivAt_const (0 : ℝ) p
  unfold partialDeriv11
  rw [h.fderiv]
  simp

private lemma partialDeriv11_R11_zero (i : Fin 3) (p : Point3) :
    partialDeriv11 R11 i p = 0 := by
  have h : HasFDerivAt R11 (0 : Point3 →L[ℝ] ℝ) p := by
    unfold R11
    exact hasFDerivAt_const (0 : ℝ) p
  unfold partialDeriv11
  rw [h.fderiv]
  simp

private lemma fderiv_Q11_apply (p v : Point3) :
    fderiv ℝ Q11 p v = 4 * v 0 := by
  have hCLM : HasFDerivAt
      (fun q : Point3 => ((4 : ℝ) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)) q)
      ((4 : ℝ) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)) p :=
    ContinuousLinearMap.hasFDerivAt (x := p) ((4 : ℝ) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3))
  have hQ : HasFDerivAt Q11 ((4 : ℝ) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)) p := by
    have hfun : Q11 = fun q : Point3 => ((4 : ℝ) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)) q := by
      funext q
      simp [Q11]
    rw [hfun]
    exact hCLM
  rw [hQ.fderiv]
  simp [ContinuousLinearMap.proj_apply, smul_eq_mul]

private lemma partialDeriv11_Q11_apply (i : Fin 3) (p : Point3) :
    partialDeriv11 Q11 i p = if i = 0 then 4 else 0 := by
  unfold partialDeriv11
  rw [fderiv_Q11_apply]
  fin_cases i <;> simp [basisVec11]

private lemma curl11_eq (p : Point3) : curl11 p = ![0, 0, 4] := by
  funext i
  fin_cases i
  · simp [curl11, partialDeriv11_R11_zero, partialDeriv11_Q11_apply]
  · simp [curl11, partialDeriv11_P11_zero, partialDeriv11_R11_zero]
  · simp [curl11, partialDeriv11_P11_zero, partialDeriv11_Q11_apply]

private lemma orientedAreaElement11_apply (θ φ : ℝ) :
    orientedAreaElement11 θ φ =
      ![16 * (Real.sin φ) ^ 2 * Real.cos θ,
        16 * (Real.sin φ) ^ 2 * Real.sin θ,
        16 * Real.sin φ * Real.cos φ] := by
  unfold orientedAreaElement11
  rw [partialPhi11_apply, partialTheta11_apply]
  unfold cross11
  funext i
  fin_cases i
  · simp
    ring
  · simp
    ring
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, mul_zero,
      sub_neg_eq_add, zero_add, mul_neg, neg_neg, sub_zero, Fin.reduceFinMk]
    calc
      4 * Real.cos φ * Real.cos θ * (4 * Real.sin φ * Real.cos θ) +
          4 * Real.cos φ * Real.sin θ * (4 * Real.sin φ * Real.sin θ)
          = 16 * Real.sin φ * Real.cos φ *
              (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = 16 * Real.sin φ * Real.cos φ := by
            rw [Real.sin_sq_add_cos_sq θ]
            ring

private lemma fluxIntegrand11_eq (θ φ : ℝ) :
    fluxIntegrand11 θ φ = 64 * Real.sin φ * Real.cos φ := by
  unfold fluxIntegrand11
  rw [curl11_eq, orientedAreaElement11_apply]
  unfold dot11
  simp
  ring

theorem p11 : p11_stmt := by
  unfold p11_stmt flux11
  have hcongr :
      (∫ φ in (0 : ℝ)..(Real.pi / 2),
        ∫ θ in (0 : ℝ)..(2 * Real.pi), fluxIntegrand11 θ φ) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2),
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          64 * Real.sin φ * Real.cos φ := by
    apply intervalIntegral.integral_congr
    intro φ _
    apply intervalIntegral.integral_congr
    intro θ _
    exact fluxIntegrand11_eq θ φ
  rw [hcongr]
  have hinner : ∀ φ : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), 64 * Real.sin φ * Real.cos φ) =
        128 * Real.pi * Real.sin φ * Real.cos φ := by
    intro φ
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
    ring
  have houter :
      (∫ φ in (0 : ℝ)..(Real.pi / 2),
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          64 * Real.sin φ * Real.cos φ) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2),
        128 * Real.pi * Real.sin φ * Real.cos φ := by
    apply intervalIntegral.integral_congr
    intro φ _
    exact hinner φ
  rw [houter]
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun φ : ℝ => 64 * Real.pi * (Real.sin φ) ^ 2)
        (128 * Real.pi * Real.sin φ * Real.cos φ) φ := by
    intro φ _
    have hsin : HasDerivAt Real.sin (Real.cos φ) φ := Real.hasDerivAt_sin φ
    have hsq : HasDerivAt (fun x : ℝ => (Real.sin x) ^ 2)
        (2 * Real.sin φ * Real.cos φ) φ := by
      have h := hsin.pow 2
      convert h using 1
      ring
    have hmul := hsq.const_mul (64 * Real.pi)
    convert hmul using 1
    ring
  have hint : IntervalIntegrable
      (fun φ : ℝ => 128 * Real.pi * Real.sin φ * Real.cos φ) volume
      (0 : ℝ) (Real.pi / 2) := by
    have hcont : Continuous (fun φ : ℝ => 128 * Real.pi * Real.sin φ * Real.cos φ) := by
      fun_prop
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_pi_div_two]

end

end awesome_exams.ma127.final.y2019_spring.p11
