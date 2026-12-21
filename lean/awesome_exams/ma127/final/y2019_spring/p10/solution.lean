module

public import awesome_exams.ma127.final.y2019_spring.p10.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p10

open MeasureTheory Filter Set
open scoped Topology Interval

public section

/-- 势函数 $F(x,y,z)=e^x\ln y+y\sin z$。 -/
private noncomputable def F10 (p : Point3) : ℝ :=
  Real.exp (p 0) * Real.log (p 1) + p 1 * Real.sin (p 2)

/-- $F$ 在点 $p$ 处的全微分（以线性映射表示）。 -/
private noncomputable def dF10 (p : Point3) : Point3 →L[ℝ] ℝ :=
  (Real.exp (p 0) * Real.log (p 1)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3) +
    (Real.exp (p 0) / p 1 + Real.sin (p 2)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (1 : Fin 3) +
    (p 1 * Real.cos (p 2)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)

private lemma hasFDerivAt_F10 (p : Point3) (hy : p 1 ≠ 0) :
    HasFDerivAt F10 (dF10 p) p := by
  let proj0 : Point3 →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)
  let proj1 : Point3 →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (1 : Fin 3)
  let proj2 : Point3 →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have h0 : HasFDerivAt (fun q : Point3 => q 0) proj0 p :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (0 : Fin 3) p
  have h1 : HasFDerivAt (fun q : Point3 => q 1) proj1 p :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (1 : Fin 3) p
  have h2 : HasFDerivAt (fun q : Point3 => q 2) proj2 p :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (2 : Fin 3) p
  have hexp0 : HasFDerivAt (fun q : Point3 => Real.exp (q 0))
      (Real.exp (p 0) • proj0) p := h0.exp
  have hlog1 : HasFDerivAt (fun q : Point3 => Real.log (q 1))
      ((p 1)⁻¹ • proj1) p := h1.log hy
  have hsin2 : HasFDerivAt (fun q : Point3 => Real.sin (q 2))
      (Real.cos (p 2) • proj2) p := h2.sin
  have hterm1 := hexp0.mul hlog1
  have hterm2 := h1.mul hsin2
  have hsum := hterm1.add hterm2
  have hfun : F10 = fun q : Point3 =>
      Real.exp (q 0) * Real.log (q 1) + q 1 * Real.sin (q 2) := by
    funext q
    rfl
  rw [hfun]
  refine HasFDerivAt.congr_fderiv hsum ?_
  -- show derivative linear maps equal
  apply ContinuousLinearMap.ext
  intro v
  simp only [dF10, proj0, proj1, proj2, add_apply,
    ContinuousLinearMap.proj_apply, smul_apply, smul_eq_mul]
  ring

private lemma dF10_apply (p v : Point3) :
    dF10 p v = P10 p * v 0 + Q10 p * v 1 + R10 p * v 2 := by
  unfold dF10 P10 Q10 R10
  simp only [add_apply, ContinuousLinearMap.proj_apply, smul_apply, smul_eq_mul]

private lemma basisVec10_0 : basisVec10 (0 : Fin 3) = ![1, 0, 0] := by
  funext i
  fin_cases i <;> simp [basisVec10]

private lemma basisVec10_1 : basisVec10 (1 : Fin 3) = ![0, 1, 0] := by
  funext i
  fin_cases i <;> simp [basisVec10]

private lemma basisVec10_2 : basisVec10 (2 : Fin 3) = ![0, 0, 1] := by
  funext i
  fin_cases i <;> simp [basisVec10]

private lemma partialDeriv10_F10_0 (p : Point3) (hy : 0 < p 1) :
    partialDeriv10 F10 0 p = P10 p := by
  have h : HasFDerivAt F10 (dF10 p) p := hasFDerivAt_F10 p (ne_of_gt hy)
  unfold partialDeriv10
  rw [h.fderiv, dF10_apply, basisVec10_0]
  simp

private lemma partialDeriv10_F10_1 (p : Point3) (hy : 0 < p 1) :
    partialDeriv10 F10 1 p = Q10 p := by
  have h : HasFDerivAt F10 (dF10 p) p := hasFDerivAt_F10 p (ne_of_gt hy)
  unfold partialDeriv10
  rw [h.fderiv, dF10_apply, basisVec10_1]
  simp

private lemma partialDeriv10_F10_2 (p : Point3) (hy : 0 < p 1) :
    partialDeriv10 F10 2 p = R10 p := by
  have h : HasFDerivAt F10 (dF10 p) p := hasFDerivAt_F10 p (ne_of_gt hy)
  unfold partialDeriv10
  rw [h.fderiv, dF10_apply, basisVec10_2]
  simp

private lemma potential10 :
    IsPotentialOn10 F10 P10 Q10 R10 domain10 := by
  unfold IsPotentialOn10
  constructor
  · intro p hp
    have hp' : 0 < p 1 := by simpa [domain10] using hp
    exact (hasFDerivAt_F10 p (ne_of_gt hp')).differentiableAt.differentiableWithinAt
  · intro p hp
    have hp' : 0 < p 1 := by simpa [domain10] using hp
    exact ⟨partialDeriv10_F10_0 p hp', partialDeriv10_F10_1 p hp',
      partialDeriv10_F10_2 p hp'⟩

private lemma continuousOn_integrand10 (γ γ' : ℝ → Point3) (a b : ℝ)
    (hγ : ∀ t : ℝ, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    (hy : ∀ t ∈ Set.uIcc a b, 0 < (γ t) 1) :
    ContinuousOn (fun t : ℝ =>
      P10 (γ t) * (γ' t) 0 + Q10 (γ t) * (γ' t) 1 + R10 (γ t) * (γ' t) 2)
      (Set.uIcc a b) := by
  have hdiff : Differentiable ℝ γ := fun t => (hγ t).differentiableAt
  have hγcont : Continuous γ := hdiff.continuous
  have hx : ContinuousOn (fun t : ℝ => (γ t) 0) (Set.uIcc a b) :=
    ((continuous_apply (0 : Fin 3)).comp hγcont).continuousOn
  have hyc : ContinuousOn (fun t : ℝ => (γ t) 1) (Set.uIcc a b) :=
    ((continuous_apply (1 : Fin 3)).comp hγcont).continuousOn
  have hz : ContinuousOn (fun t : ℝ => (γ t) 2) (Set.uIcc a b) :=
    ((continuous_apply (2 : Fin 3)).comp hγcont).continuousOn
  have hyne : ∀ t ∈ Set.uIcc a b, (γ t) 1 ≠ 0 := fun t ht => ne_of_gt (hy t ht)
  have hexpx : ContinuousOn (fun t : ℝ => Real.exp ((γ t) 0)) (Set.uIcc a b) :=
    Real.continuous_exp.comp_continuousOn hx
  have hlogy : ContinuousOn (fun t : ℝ => Real.log ((γ t) 1)) (Set.uIcc a b) :=
    hyc.log hyne
  have hsinz : ContinuousOn (fun t : ℝ => Real.sin ((γ t) 2)) (Set.uIcc a b) :=
    Real.continuous_sin.comp_continuousOn hz
  have hcosz : ContinuousOn (fun t : ℝ => Real.cos ((γ t) 2)) (Set.uIcc a b) :=
    Real.continuous_cos.comp_continuousOn hz
  have hP : ContinuousOn (fun t : ℝ => P10 (γ t)) (Set.uIcc a b) := by
    unfold P10
    exact hexpx.mul hlogy
  have hQ : ContinuousOn (fun t : ℝ => Q10 (γ t)) (Set.uIcc a b) := by
    unfold Q10
    exact (hexpx.div hyc hyne).add hsinz
  have hR : ContinuousOn (fun t : ℝ => R10 (γ t)) (Set.uIcc a b) := by
    unfold R10
    exact hyc.mul hcosz
  have hγ0 : ContinuousOn (fun t : ℝ => (γ' t) 0) (Set.uIcc a b) :=
    ((continuous_apply (0 : Fin 3)).comp hγ').continuousOn
  have hγ1 : ContinuousOn (fun t : ℝ => (γ' t) 1) (Set.uIcc a b) :=
    ((continuous_apply (1 : Fin 3)).comp hγ').continuousOn
  have hγ2 : ContinuousOn (fun t : ℝ => (γ' t) 2) (Set.uIcc a b) :=
    ((continuous_apply (2 : Fin 3)).comp hγ').continuousOn
  exact ((hP.mul hγ0).add (hQ.mul hγ1)).add (hR.mul hγ2)

private lemma line_integral_deriv (γ γ' : ℝ → Point3) (a b t : ℝ)
    (hγ : HasDerivAt γ (γ' t) t) (ht : t ∈ Set.uIcc a b)
    (hy : ∀ t ∈ Set.uIcc a b, 0 < (γ t) 1) :
    HasDerivAt (fun s : ℝ => F10 (γ s))
      (P10 (γ t) * (γ' t) 0 + Q10 (γ t) * (γ' t) 1 + R10 (γ t) * (γ' t) 2) t := by
  have hyt : 0 < (γ t) 1 := hy t ht
  have hF : HasFDerivAt F10 (dF10 (γ t)) (γ t) :=
    hasFDerivAt_F10 (γ t) (ne_of_gt hyt)
  have hcomp : HasDerivAt (fun s : ℝ => F10 (γ s)) (dF10 (γ t) (γ' t)) t :=
    hF.comp_hasDerivAt t hγ
  rw [dF10_apply] at hcomp
  exact hcomp

theorem p10_1 : p10_1_stmt := by
  unfold p10_1_stmt IsExactOn10
  exact ⟨F10, potential10⟩

theorem p10_2 : p10_2_stmt := by
  intro γ γ' a b hab hγ hγ' hstart hend hy
  let I : ℝ → ℝ := fun t =>
    P10 (γ t) * (γ' t) 0 + Q10 (γ t) * (γ' t) 1 + R10 (γ t) * (γ' t) 2
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => F10 (γ s)) (I t) t := by
    intro t ht
    exact line_integral_deriv γ γ' a b t (hγ t) ht hy
  have hcont : ContinuousOn I (Set.uIcc a b) :=
    continuousOn_integrand10 γ γ' a b hγ hγ' hy
  have hint : IntervalIntegrable I volume a b := hcont.intervalIntegrable
  have hFTC : (∫ t in a..b, I t) = F10 (γ b) - F10 (γ a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  unfold lineIntegral10
  have hline : (∫ t in a..b,
      P10 (γ t) * (γ' t) 0 + Q10 (γ t) * (γ' t) 1 + R10 (γ t) * (γ' t) 2) =
      ∫ t in a..b, I t := rfl
  rw [hline, hFTC, hstart, hend]
  unfold F10 start10 end10
  simp [Real.log_one, Real.sin_pi]

theorem p10 : p10_stmt := by
  unfold p10_stmt
  exact ⟨p10_1, p10_2⟩

end

end awesome_exams.ma127.final.y2019_spring.p10
