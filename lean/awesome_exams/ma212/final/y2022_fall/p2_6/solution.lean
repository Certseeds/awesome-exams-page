module

public import awesome_exams.ma212.final.y2022_fall.p2_6.statement
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p2_6

open MeasureTheory ProbabilityTheory
open scoped Real ENNReal

public section

private noncomputable def Tlin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)) !![1, 1; 1, -1]

private noncomputable def Tcl : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap Tlin

private lemma Tcl_apply (p : ℝ × ℝ) : Tcl p = (p.1 + p.2, p.1 - p.2) := by
  change Tlin p = (p.1 + p.2, p.1 - p.2)
  unfold Tlin
  rw [Matrix.toLin_finTwoProd_apply]
  norm_num
  ring

private lemma Tcl_det : Tcl.det = -2 := by
  change (LinearMap.toContinuousLinearMap Tlin).det = -2
  rw [LinearMap.det_toContinuousLinearMap]
  change LinearMap.det ((Matrix.toLin (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ)) !![1, 1; 1, -1]) = -2
  rw [LinearMap.det_toLin]
  rw [Matrix.det_fin_two]
  norm_num

private lemma Tcl_injective : Function.Injective Tcl := by
  intro p q h
  simp only [Tcl_apply] at h
  have h1 : p.1 + p.2 = q.1 + q.2 := congrArg Prod.fst h
  have h2 : p.1 - p.2 = q.1 - q.2 := congrArg Prod.snd h
  ext <;> linarith

private lemma Tcl_surjective : Function.Surjective Tcl := by
  intro q
  refine ⟨((q.1 + q.2) / 2, (q.1 - q.2) / 2), ?_⟩
  simp only [Tcl_apply]
  ext <;> ring

private lemma pdf_step (p : ℝ × ℝ) :
    |Tcl.det| * bivariateNormalPDF 4 2 2 2 0 (Tcl p).1 (Tcl p).2 =
      bivariateNormalPDF 3 1 1 1 0 p.1 p.2 := by
  rw [Tcl_det]
  have habs : |(-2 : ℝ)| = 2 := by norm_num
  rw [habs, Tcl_apply]
  have hc1 : (0 : ℝ) < 4 ∧ (0 : ℝ) < 2 ∧ ((0 : ℝ) ^ 2) < 1 := by norm_num
  have hc2 : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ ((0 : ℝ) ^ 2) < 1 := by norm_num
  simp only [bivariateNormalPDF, if_pos hc1, if_pos hc2]
  norm_num
  have hexp : (1 / 2 : ℝ) *
      ((p.1 + p.2 - 4) ^ 2 / 2 + (p.1 - p.2 - 2) ^ 2 / 2) =
      (1 / 2 : ℝ) * ((p.1 - 3) ^ 2 + (p.2 - 1) ^ 2) := by ring
  rw [show -(1 / 2 * ((p.1 + p.2 - 4) ^ 2 / 2 + (p.1 - p.2 - 2) ^ 2 / 2)) =
      -(1 / 2 * ((p.1 - 3) ^ 2 + (p.2 - 1) ^ 2)) by rw [hexp]]
  ring

theorem p2_6 : p2_6_stmt := by
  apply Measure.ext
  intro S hS
  have hTfun : (fun p : ℝ × ℝ => (p.1 + p.2, p.1 - p.2)) = ⇑Tcl := by
    funext p
    exact (Tcl_apply p).symm
  rw [hTfun]
  have hpre : MeasurableSet (Tcl ⁻¹' S) := hS.preimage Tcl.continuous.measurable
  have hleft : (bivariateNormal 3 1 1 1 0).map ⇑Tcl S =
      ∫⁻ p in Tcl ⁻¹' S,
        ENNReal.ofReal (bivariateNormalPDF 3 1 1 1 0 p.1 p.2) ∂volume := by
    rw [Measure.map_apply_of_aemeasurable Tcl.continuous.measurable.aemeasurable hS]
    simp only [bivariateNormal]
    rw [MeasureTheory.withDensity_apply' _ (Tcl ⁻¹' S)]
  have hnew : bivariateNormal 4 2 2 2 0 S =
      ∫⁻ q in S,
        ENNReal.ofReal (bivariateNormalPDF 4 2 2 2 0 q.1 q.2) ∂volume := by
    simp only [bivariateNormal]
    rw [MeasureTheory.withDensity_apply' _ S]
  have hchange := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) (f := ⇑Tcl) (f' := fun _ => Tcl) (s := Tcl ⁻¹' S)
    (g := fun q : ℝ × ℝ =>
      ENNReal.ofReal (bivariateNormalPDF 4 2 2 2 0 q.1 q.2))
    hpre (fun _ _ => Tcl.hasFDerivWithinAt) Tcl_injective.injOn
  have himg : Tcl '' (Tcl ⁻¹' S) = S := Set.image_preimage_eq S Tcl_surjective
  have htrans : ∫⁻ q in S,
        ENNReal.ofReal (bivariateNormalPDF 4 2 2 2 0 q.1 q.2) ∂volume =
      ∫⁻ p in Tcl ⁻¹' S,
        ENNReal.ofReal (bivariateNormalPDF 3 1 1 1 0 p.1 p.2) ∂volume := by
    rw [himg] at hchange
    rw [hchange]
    apply lintegral_congr
    intro p
    rw [← ENNReal.ofReal_mul (abs_nonneg Tcl.det)]
    congr 1
    exact pdf_step p
  calc (bivariateNormal 3 1 1 1 0).map ⇑Tcl S
      = ∫⁻ p in Tcl ⁻¹' S,
          ENNReal.ofReal (bivariateNormalPDF 3 1 1 1 0 p.1 p.2) ∂volume := hleft
    _ = ∫⁻ q in S,
          ENNReal.ofReal (bivariateNormalPDF 4 2 2 2 0 q.1 q.2) ∂volume := htrans.symm
    _ = bivariateNormal 4 2 2 2 0 S := hnew.symm

end

end awesome_exams.ma212.final.y2022_fall.p2_6
