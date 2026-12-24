module

public import awesome_exams.ma212.final.y2022_fall.p2_5.statement
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p2_5

open MeasureTheory ProbabilityTheory
open scoped Real

public section

private noncomputable def matCL (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ))
      !![a, b; c, d])

private lemma matCL_apply (a b c d : ℝ) (p : ℝ × ℝ) :
    matCL a b c d p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := by
  unfold matCL
  change ((Matrix.toLin (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ)) !![a, b; c, d]) p = _
  rw [Matrix.toLin_finTwoProd_apply]

private lemma matCL_det (a b c d : ℝ) :
    (matCL a b c d).det = a * d - b * c := by
  unfold matCL
  rw [LinearMap.det_toContinuousLinearMap]
  change LinearMap.det ((Matrix.toLin (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ)) !![a, b; c, d]) = _
  rw [LinearMap.det_toLin, Matrix.det_fin_two]
  simp

private noncomputable def reflX : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := matCL (-1) 0 0 1
private noncomputable def reflY : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := matCL 1 0 0 (-1)

private lemma reflX_apply (p : ℝ × ℝ) : reflX p = (-p.1, p.2) := by
  simp only [reflX, matCL_apply]
  ring_nf

private lemma reflY_apply (p : ℝ × ℝ) : reflY p = (p.1, -p.2) := by
  simp only [reflY, matCL_apply]
  ring_nf

private lemma reflX_injective : Function.Injective reflX := by
  intro p q h
  simp only [reflX_apply, Prod.mk.injEq] at h
  ext
  · linarith [h.1]
  · exact h.2

private lemma reflY_injective : Function.Injective reflY := by
  intro p q h
  simp only [reflY_apply, Prod.mk.injEq] at h
  ext
  · exact h.1
  · linarith [h.2]

private lemma measurableSet_unitDisk : MeasurableSet unitDisk := by
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  change MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (1 : ℝ)}
  exact (isClosed_le hcont continuous_const).measurableSet

private lemma reflX_image : reflX '' unitDisk = unitDisk := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp only [unitDisk, Set.mem_ofPred_eq, reflX_apply] at hq ⊢
    nlinarith [hq]
  · intro hp
    simp only [unitDisk, Set.mem_ofPred_eq] at hp
    refine ⟨reflX p, ?_, ?_⟩
    · simp only [unitDisk, Set.mem_ofPred_eq, reflX_apply]
      nlinarith [hp]
    · simp only [reflX_apply]
      ext <;> simp

private lemma reflY_image : reflY '' unitDisk = unitDisk := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp only [unitDisk, Set.mem_ofPred_eq, reflY_apply] at hq ⊢
    nlinarith [hq]
  · intro hp
    simp only [unitDisk, Set.mem_ofPred_eq] at hp
    refine ⟨reflY p, ?_, ?_⟩
    · simp only [unitDisk, Set.mem_ofPred_eq, reflY_apply]
      nlinarith [hp]
    · simp only [reflY_apply]
      ext <;> simp

private lemma integral_disk_comp_reflX (g : ℝ × ℝ → ℝ) :
    ∫ p in unitDisk, g p ∂volume = ∫ p in unitDisk, g (reflX p) ∂volume := by
  have hdet : reflX.det = -1 := by
    rw [reflX, matCL_det]
    norm_num
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f := ⇑reflX) (f' := fun _ => reflX) (s := unitDisk)
    (g := g) measurableSet_unitDisk
    (fun _ _ => reflX.hasFDerivWithinAt) reflX_injective.injOn
  rw [reflX_image] at h
  simpa [hdet] using h

private lemma integral_disk_comp_reflY (g : ℝ × ℝ → ℝ) :
    ∫ p in unitDisk, g p ∂volume = ∫ p in unitDisk, g (reflY p) ∂volume := by
  have hdet : reflY.det = -1 := by
    rw [reflY, matCL_det]
    norm_num
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f := ⇑reflY) (f' := fun _ => reflY) (s := unitDisk)
    (g := g) measurableSet_unitDisk
    (fun _ _ => reflY.hasFDerivWithinAt) reflY_injective.injOn
  rw [reflY_image] at h
  simpa [hdet] using h

private lemma integral_uniformDisk (f : ℝ × ℝ → ℝ) :
    ∫ p : ℝ × ℝ, f p ∂uniformDisk =
      (volume unitDisk)⁻¹.toReal * ∫ p in unitDisk, f p ∂volume := by
  unfold uniformDisk ProbabilityTheory.cond
  rw [MeasureTheory.integral_smul_measure]
  simp [smul_eq_mul]

private lemma integral_unitDisk_odd_X (f : ℝ × ℝ → ℝ)
    (hf : ∀ p ∈ unitDisk, f (reflX p) = - f p) :
    ∫ p in unitDisk, f p ∂volume = 0 := by
  have h := integral_disk_comp_reflX f
  rw [show (∫ p in unitDisk, f (reflX p) ∂volume) =
      ∫ p in unitDisk, (-f p) ∂volume by
    apply setIntegral_congr_fun measurableSet_unitDisk
    intro p hp
    exact hf p hp] at h
  rw [MeasureTheory.integral_neg] at h
  linarith

private lemma integral_unitDisk_odd_Y (f : ℝ × ℝ → ℝ)
    (hf : ∀ p ∈ unitDisk, f (reflY p) = - f p) :
    ∫ p in unitDisk, f p ∂volume = 0 := by
  have h := integral_disk_comp_reflY f
  rw [show (∫ p in unitDisk, f (reflY p) ∂volume) =
      ∫ p in unitDisk, (-f p) ∂volume by
    apply setIntegral_congr_fun measurableSet_unitDisk
    intro p hp
    exact hf p hp] at h
  rw [MeasureTheory.integral_neg] at h
  linarith

theorem p2_5 : p2_5_stmt := by
  have hmx : ∫ p : ℝ × ℝ, p.1 ∂uniformDisk = 0 := by
    rw [integral_uniformDisk]
    have hdisk : ∫ p in unitDisk, p.1 ∂volume = 0 := by
      apply integral_unitDisk_odd_X
      intro p hp
      simp [reflX_apply]
    rw [hdisk, mul_zero]
  have hmy : ∫ p : ℝ × ℝ, p.2 ∂uniformDisk = 0 := by
    rw [integral_uniformDisk]
    have hdisk : ∫ p in unitDisk, p.2 ∂volume = 0 := by
      apply integral_unitDisk_odd_Y
      intro p hp
      simp [reflY_apply]
    rw [hdisk, mul_zero]
  have hcov : ProbabilityTheory.covariance (fun p : ℝ × ℝ => p.1)
      (fun p : ℝ × ℝ => p.2) uniformDisk = 0 := by
    unfold ProbabilityTheory.covariance
    rw [hmx, hmy]
    simp only [sub_zero]
    rw [integral_uniformDisk]
    have hdisk : ∫ p in unitDisk, p.1 * p.2 ∂volume = 0 := by
      apply integral_unitDisk_odd_X
      intro p hp
      simp [reflX_apply]
    rw [hdisk, mul_zero]
  constructor
  · exact hcov
  · unfold correlation
    rw [hcov]
    simp

end

end awesome_exams.ma212.final.y2022_fall.p2_5
