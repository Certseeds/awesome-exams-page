module

public import awesome_exams.ma127.final.y2025_spring.p7.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p7

open MeasureTheory Set

public section

private noncomputable def e7 : P3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2

private lemma e7_measurePreserving :
    MeasurePreserving e7 (volume : Measure P3)
      (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
  MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin 3 => (volume : Measure ℝ)) 2

private lemma e7_fst (p : P3) : (e7 p).1 = p 2 := by
  simp [e7, MeasurableEquiv.piFinSuccAbove_apply]

private lemma e7_snd_0 (p : P3) : (e7 p).2 0 = p 0 := by
  simp [e7, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth_apply, Fin.succAbove]

private lemma e7_snd_1 (p : P3) : (e7 p).2 1 = p 1 := by
  simp [e7, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth_apply, Fin.succAbove]

private noncomputable def scaleVec7 : Fin 2 → ℝ :=
  ![1 / Real.sqrt 2, 1]

private noncomputable def scaleMat7 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal scaleVec7

private noncomputable def scale7 : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  ⇑(Matrix.toLin' scaleMat7)

private lemma scale7_apply (u : Fin 2 → ℝ) :
    scale7 u = fun i : Fin 2 => scaleVec7 i * u i := by
  unfold scale7 scaleMat7
  rw [Matrix.diagonal_toLin']
  funext i
  simp [LinearMap.pi_apply, scaleVec7]

private lemma scale7_apply_0 (u : Fin 2 → ℝ) :
    scale7 u 0 = u 0 / Real.sqrt 2 := by
  rw [scale7_apply]
  simp [scaleVec7]
  ring

private lemma scale7_apply_1 (u : Fin 2 → ℝ) :
    scale7 u 1 = u 1 := by
  rw [scale7_apply]
  simp [scaleVec7]

private lemma scaleMat7_det : scaleMat7.det = 1 / Real.sqrt 2 := by
  unfold scaleMat7
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_two, scaleVec7]

private lemma scaleMat7_det_ne_zero : scaleMat7.det ≠ 0 := by
  rw [scaleMat7_det]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  positivity

private lemma scale7_map_volume :
    Measure.map scale7 (volume : Measure (Fin 2 → ℝ)) =
      ENNReal.ofReal (Real.sqrt 2) • (volume : Measure (Fin 2 → ℝ)) := by
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := scaleMat7) scaleMat7_det_ne_zero
  have hfun : (⇑(Matrix.toLin' scaleMat7) : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = scale7 := rfl
  rw [hfun] at h
  have hdet : |scaleMat7.det⁻¹| = Real.sqrt 2 := by
    rw [scaleMat7_det]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hval : (1 / Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      field_simp [hs2.ne']
    rw [hval, abs_of_pos hs2]
  rw [hdet] at h
  exact h

private def disk7 : Set (Fin 2 → ℝ) :=
  {u : Fin 2 → ℝ | u 0 ^ 2 + u 1 ^ 2 ≤ 1}

private def ellipse7Pi : Set (Fin 2 → ℝ) :=
  {u : Fin 2 → ℝ | 2 * u 0 ^ 2 + u 1 ^ 2 ≤ 1}

private def diskR : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1}

private lemma disk7_measurable : MeasurableSet disk7 := by
  have hcont : Continuous fun u : Fin 2 → ℝ => u 0 ^ 2 + u 1 ^ 2 := by fun_prop
  exact measurableSet_le hcont.measurable measurable_const

private lemma ellipse7Pi_measurable : MeasurableSet ellipse7Pi := by
  have hcont : Continuous fun u : Fin 2 → ℝ => 2 * u 0 ^ 2 + u 1 ^ 2 := by fun_prop
  exact measurableSet_le hcont.measurable measurable_const

private lemma diskR_measurable : MeasurableSet diskR := by
  have hcont : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
  exact measurableSet_le hcont.measurable measurable_const

private lemma ellipse7_measurable : MeasurableSet ellipse7 := by
  have hcont : Continuous fun p : ℝ × ℝ => 2 * p.1 ^ 2 + p.2 ^ 2 := by fun_prop
  exact measurableSet_le hcont.measurable measurable_const

private lemma ellipse7_subset_diskR : ellipse7 ⊆ diskR := by
  intro p hp
  simp only [ellipse7, diskR, Set.mem_ofPred_eq] at hp ⊢
  nlinarith [sq_nonneg p.1]

private lemma diskR_compact : IsCompact diskR := by
  have hclosed : IsClosed diskR := by
    have hcont : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
    exact isClosed_le hcont continuous_const
  have hsub : diskR ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro q hq
    simp only [diskR, Set.mem_ofPred_eq] at hq
    refine ⟨?_, ?_⟩
    · have h0 : q.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.2]
      exact abs_le.mp ((sq_le_one_iff_abs_le_one q.1).mp h0)
    · have h1 : q.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.1]
      exact abs_le.mp ((sq_le_one_iff_abs_le_one q.2).mp h1)
  exact IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) hclosed hsub

private lemma ellipse7_compact : IsCompact ellipse7 := by
  have hclosed : IsClosed ellipse7 := by
    have hcont : Continuous fun p : ℝ × ℝ => 2 * p.1 ^ 2 + p.2 ^ 2 := by fun_prop
    exact isClosed_le hcont continuous_const
  exact IsCompact.of_isClosed_subset diskR_compact hclosed ellipse7_subset_diskR

private lemma scale7_preimage_ellipse : scale7 ⁻¹' ellipse7Pi = disk7 := by
  ext u
  simp only [Set.mem_preimage, ellipse7Pi, disk7, Set.mem_ofPred_eq]
  rw [scale7_apply_0, scale7_apply_1]
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> intro h
  · have h' : 2 * (u 0 / Real.sqrt 2) ^ 2 + u 1 ^ 2 ≤ 1 := h
    field_simp [hs2pos.ne'] at h' ⊢
    nlinarith [hs2sq]
  · have h' : 2 * (u 0 / Real.sqrt 2) ^ 2 + u 1 ^ 2 ≤ 1 := by
      field_simp [hs2pos.ne']
      nlinarith [hs2sq, h]
    exact h'

private lemma ellipse_integral_eq (h : (Fin 2 → ℝ) → ℝ) (hh : Measurable h) :
    (∫ u in ellipse7Pi, h u) =
      (1 / Real.sqrt 2) * ∫ u in disk7, h (scale7 u) := by
  let F : (Fin 2 → ℝ) → ℝ := ellipse7Pi.indicator h
  have hFmeas : Measurable F := hh.indicator ellipse7Pi_measurable
  have hscale_meas : Measurable scale7 := by
    have hcont : Continuous scale7 := by
      unfold scale7 scaleMat7
      exact (LinearMap.continuous_on_pi _)
    exact hcont.measurable
  have hFcomp : ∀ u : Fin 2 → ℝ, F (scale7 u) = disk7.indicator (fun u => h (scale7 u)) u := by
    intro u
    by_cases hu : u ∈ disk7
    · have hEu : scale7 u ∈ ellipse7Pi := by
        have hmem : u ∈ scale7 ⁻¹' ellipse7Pi := by
          rw [scale7_preimage_ellipse]
          exact hu
        simpa using hmem
      simp [F, Set.indicator_of_mem hEu, Set.indicator_of_mem hu]
    · have hEu : scale7 u ∉ ellipse7Pi := by
        intro hmem
        have hmem' : u ∈ scale7 ⁻¹' ellipse7Pi := by simpa using hmem
        rw [scale7_preimage_ellipse] at hmem'
        exact hu hmem'
      simp [F, Set.indicator_of_notMem hEu, Set.indicator_of_notMem hu]
  have hDisk : (∫ u in disk7, h (scale7 u)) = ∫ u : Fin 2 → ℝ, F (scale7 u) := by
    rw [show (∫ u in disk7, h (scale7 u)) =
        ∫ u : Fin 2 → ℝ, disk7.indicator (fun u => h (scale7 u)) u from
      (integral_indicator disk7_measurable).symm]
    apply integral_congr_ae
    filter_upwards with u
    exact (hFcomp u).symm
  have hmapint : (∫ u : Fin 2 → ℝ, F (scale7 u)) =
      ∫ y : Fin 2 → ℝ, F y ∂Measure.map scale7 (volume : Measure (Fin 2 → ℝ)) := by
    rw [MeasureTheory.integral_map hscale_meas.aemeasurable hFmeas.aestronglyMeasurable]
  have hsmul : (∫ y : Fin 2 → ℝ, F y ∂Measure.map scale7 (volume : Measure (Fin 2 → ℝ))) =
      Real.sqrt 2 * ∫ y in ellipse7Pi, h y := by
    rw [scale7_map_volume, MeasureTheory.integral_smul_measure]
    have hc : (ENNReal.ofReal (Real.sqrt 2)).toReal = Real.sqrt 2 := by
      rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rw [hc, smul_eq_mul]
    congr 1
    exact integral_indicator ellipse7Pi_measurable
  have hEq : (∫ u in disk7, h (scale7 u)) = Real.sqrt 2 * ∫ y in ellipse7Pi, h y := by
    rw [hDisk, hmapint, hsmul]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hEq]
  field_simp [hs2]

private lemma ellipse7_integral_eq_diskR (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    (∫ p in ellipse7, f p) =
      (1 / Real.sqrt 2) * ∫ q in diskR, f (q.1 / Real.sqrt 2, q.2) := by
  have hpreE : (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹' ellipse7 = ellipse7Pi := by
    ext u
    simp [ellipse7, ellipse7Pi, MeasurableEquiv.finTwoArrow_apply]
  have hpreD : (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹' diskR = disk7 := by
    ext u
    simp [diskR, disk7, MeasurableEquiv.finTwoArrow_apply]
  have h1 : (∫ u in ellipse7Pi, f (u 0, u 1)) = ∫ p in ellipse7, f p := by
    rw [← hpreE]
    exact (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding f ellipse7
  have hmeas_pi : Measurable (fun u : Fin 2 → ℝ => f (u 0, u 1)) :=
    hf.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have h2 := ellipse_integral_eq (fun u : Fin 2 → ℝ => f (u 0, u 1)) hmeas_pi
  have h3 : (∫ u in disk7, f (scale7 u 0, scale7 u 1)) =
      ∫ q in diskR, f (q.1 / Real.sqrt 2, q.2) := by
    have hfun : (fun u : Fin 2 → ℝ => f (scale7 u 0, scale7 u 1)) =
        fun u : Fin 2 → ℝ =>
          (fun q : ℝ × ℝ => f (q.1 / Real.sqrt 2, q.2))
            (MeasurableEquiv.finTwoArrow (α := ℝ) u) := by
      funext u
      rw [scale7_apply_0, scale7_apply_1]
      rfl
    rw [hfun, ← hpreD]
    exact (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
      (fun q : ℝ × ℝ => f (q.1 / Real.sqrt 2, q.2)) diskR
  rw [← h1, h2, h3]

private lemma real_disk_integral_pow (k : ℕ) :
    (∫ q in diskR, (q.1 ^ 2 + q.2 ^ 2) ^ k) = Real.pi / ((k : ℝ) + 1) := by
  let g : ℝ × ℝ → ℝ := fun q => (q.1 ^ 2 + q.2 ^ 2) ^ k
  have hstep1 : (∫ q in diskR, g q) = ∫ q : ℝ × ℝ, diskR.indicator g q :=
    (integral_indicator diskR_measurable).symm
  change (∫ q in diskR, g q) = Real.pi / ((k : ℝ) + 1)
  rw [hstep1]
  have hstep2 : (∫ q : ℝ × ℝ, diskR.indicator g q) =
      ∫ p in polarCoord.target, p.1 • diskR.indicator g (polarCoord.symm p) :=
    (integral_comp_polarCoord_symm (diskR.indicator g)).symm
  rw [hstep2]
  have hEq : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • diskR.indicator g (polarCoord.symm p))
      (fun p : ℝ × ℝ => (if p.1 ≤ 1 then p.1 ^ (2 * k + 1) else 0) * 1)
      polarCoord.target := by
    intro p hp
    change p.1 • diskR.indicator g (polarCoord.symm p) =
      (if p.1 ≤ 1 then p.1 ^ (2 * k + 1) else 0) * 1
    rw [polarCoord_target] at hp
    have hr : 0 < p.1 := hp.1
    have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have hmemS : polarCoord.symm p ∈ diskR ↔ p.1 ≤ 1 := by
      dsimp [diskR]
      rw [hnorm]
      constructor
      · intro h
        nlinarith [sq_nonneg (p.1 - 1), hr, h]
      · intro h
        nlinarith [mul_le_mul_of_nonneg_left h hr.le, sq_nonneg p.1]
    have hgval : g (polarCoord.symm p) = p.1 ^ (2 * k) := by
      dsimp [g]
      rw [hnorm, ← pow_mul]
    by_cases hle : p.1 ≤ 1
    · have hmem : polarCoord.symm p ∈ diskR := hmemS.mpr hle
      simp only [Set.indicator_of_mem hmem, hgval, hle, mul_one, smul_eq_mul]
      rw [pow_succ']
      simp
    · have hnot : polarCoord.symm p ∉ diskR := fun h => hle (hmemS.mp h)
      rw [Set.indicator_of_notMem hnot]
      simp [hle]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hEq]
  rw [polarCoord_target]
  have hsep : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (if p.1 ≤ 1 then p.1 ^ (2 * k + 1) else 0) * 1) =
      (∫ r in Ioi (0 : ℝ), (if r ≤ 1 then r ^ (2 * k + 1) else 0)) *
        ∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.setIntegral_prod_mul
      (fun r : ℝ => (if r ≤ 1 then r ^ (2 * k + 1) else 0))
      (fun _ : ℝ => (1 : ℝ)) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  rw [hsep]
  have hr_int : (∫ r in Ioi (0 : ℝ), (if r ≤ 1 then r ^ (2 * k + 1) else 0)) =
      (1 : ℝ) / ((2 * k : ℝ) + 2) := by
    have hind : (fun r : ℝ => if r ≤ 1 then r ^ (2 * k + 1) else 0) =
        (Iic 1).indicator (fun r : ℝ => r ^ (2 * k + 1)) := by
      funext r; simp [Set.indicator]
    rw [hind, setIntegral_indicator measurableSet_Iic]
    have hinter : Ioi (0 : ℝ) ∩ Iic 1 = Ioc (0 : ℝ) 1 := by
      ext r
      simp [Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
    rw [hinter]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_pow]
    norm_num
    ring
  have htheta_int : (∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]
    rw [max_eq_left (by linarith [Real.pi_pos])]
    ring
  rw [hr_int, htheta_int]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((2 * k : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hk, hk2]

private lemma disk7_integral_pow (k : ℕ) :
    (∫ u in disk7, (u 0 ^ 2 + u 1 ^ 2) ^ k) = Real.pi / ((k : ℝ) + 1) := by
  unfold disk7
  have hpre : (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹' diskR =
      {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 ≤ 1} := by
    ext p
    simp [diskR, MeasurableEquiv.finTwoArrow_apply]
  rw [← hpre]
  have hfun : (fun p : Fin 2 → ℝ => (p 0 ^ 2 + p 1 ^ 2) ^ k) =
      fun p : Fin 2 → ℝ => ((MeasurableEquiv.finTwoArrow (α := ℝ) p).1 ^ 2 +
        (MeasurableEquiv.finTwoArrow (α := ℝ) p).2 ^ 2) ^ k := by
    funext p
    simp [MeasurableEquiv.finTwoArrow_apply]
  rw [hfun]
  exact ((volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
    (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2) ^ k) diskR).trans (real_disk_integral_pow k)

private lemma partial7_0 (p : P3) :
    partial7 (fun q : P3 => vecF7 q 0) 0 p = 3 * p 1 ^ 2 := by
  unfold partial7
  have hslice :
      (fun t : ℝ => (fun q : P3 => vecF7 q 0)
        (Function.update p 0 (p 0 + t))) =
        fun t : ℝ => 3 * (p 0 + t) * p 1 ^ 2 +
          Real.exp (p 1 ^ 2) * Real.cos (p 1 ^ 2 + p 2 ^ 2) := by
    funext t
    simp [vecF7, Function.update]
  rw [hslice]
  have hlin : HasDerivAt (fun t : ℝ => 3 * (p 0 + t) * p 1 ^ 2) (3 * p 1 ^ 2) 0 := by
    have h : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    have h2 := (h.const_mul 3).mul_const (p 1 ^ 2)
    convert h2 using 1
    ring
  have hconst : HasDerivAt (fun _ : ℝ =>
      Real.exp (p 1 ^ 2) * Real.cos (p 1 ^ 2 + p 2 ^ 2)) 0 0 :=
    hasDerivAt_const 0 _
  have h := hlin.fun_add hconst
  convert h.deriv using 1
  ring

private lemma partial7_1 (p : P3) :
    partial7 (fun q : P3 => vecF7 q 1) 1 p = 6 * p 0 ^ 2 - p 2 ^ 2 := by
  unfold partial7
  have hslice :
      (fun t : ℝ => (fun q : P3 => vecF7 q 1)
        (Function.update p 1 (p 1 + t))) =
        fun t : ℝ => 6 * p 0 ^ 2 * (p 1 + t) - (p 1 + t) * p 2 ^ 2 := by
    funext t
    simp [vecF7, Function.update]
  rw [hslice]
  have hlin : HasDerivAt (fun t : ℝ => 6 * p 0 ^ 2 * (p 1 + t) - (p 1 + t) * p 2 ^ 2)
      (6 * p 0 ^ 2 - p 2 ^ 2) 0 := by
    have h : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
    have h2 := (h.const_mul (6 * p 0 ^ 2))
    have h3 := (h.mul_const (p 2 ^ 2))
    have hsub := h2.fun_sub h3
    convert hsub using 1
    ring
  convert hlin.deriv using 1

private lemma partial7_2 (p : P3) :
    partial7 (fun q : P3 => vecF7 q 2) 2 p = p 2 ^ 2 := by
  unfold partial7
  have hslice :
      (fun t : ℝ => (fun q : P3 => vecF7 q 2)
        (Function.update p 2 (p 2 + t))) =
        fun t : ℝ => (p 2 + t) ^ 3 / 3 + Real.log (p 0 ^ 2 + p 1 ^ 2) := by
    funext t
    simp [vecF7, Function.update]
  rw [hslice]
  have hcube : HasDerivAt (fun t : ℝ => (p 2 + t) ^ 3 / 3) (p 2 ^ 2) 0 := by
    have h : HasDerivAt (fun t : ℝ => p 2 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 2)
    have h3 := (h.pow 3).div_const 3
    convert h3 using 1
    ring
  have hconst : HasDerivAt (fun _ : ℝ => Real.log (p 0 ^ 2 + p 1 ^ 2)) 0 0 :=
    hasDerivAt_const 0 _
  have h := hcube.fun_add hconst
  convert h.deriv using 1
  ring

private lemma divF7_eq (p : P3) : divF7 p = 6 * p 0 ^ 2 + 3 * p 1 ^ 2 := by
  unfold divF7
  rw [Fin.sum_univ_three]
  simp [partial7_0, partial7_1, partial7_2]
  ring

private def region7C : Set (ℝ × (Fin 2 → ℝ)) :=
  {q : ℝ × (Fin 2 → ℝ) | 0 ≤ q.1 ∧ q.1 ≤ 1 - 2 * (q.2 0) ^ 2 - (q.2 1) ^ 2}

private lemma preimage_region7C : e7 ⁻¹' region7C = region7 := by
  ext p
  simp only [Set.mem_preimage, region7C, region7, Set.mem_ofPred_eq]
  rw [e7_fst, e7_snd_0, e7_snd_1]

private lemma region7C_measurable : MeasurableSet region7C := by
  have hc : Continuous fun q : ℝ × (Fin 2 → ℝ) => 1 - 2 * (q.2 0) ^ 2 - (q.2 1) ^ 2 := by
    fun_prop
  exact (measurableSet_le continuous_const.measurable continuous_fst.measurable).inter
    (measurableSet_le continuous_fst.measurable hc.measurable)

private lemma region7_measurable : MeasurableSet region7 := by
  rw [← preimage_region7C]
  exact region7C_measurable.preimage e7.measurable

private lemma region7C_subset_box :
    region7C ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
  intro q hq
  simp only [region7C, Set.mem_ofPred_eq] at hq
  rcases hq with ⟨hq0, hq1⟩
  have hell : 2 * (q.2 0) ^ 2 + (q.2 1) ^ 2 ≤ 1 := by linarith
  have hnorm : ‖q.2‖ ≤ 1 := by
    have hsup : ‖q.2‖ = max |q.2 0| |q.2 1| := by
      rw [Pi.norm_def]
      have hfin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [hfin]
      simp [Finset.sup_insert, Finset.sup_singleton]
    rw [hsup]
    apply max_le
    · have h0 : q.2 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q.2 1)]
      exact (sq_le_one_iff_abs_le_one (q.2 0)).mp h0
    · have h1 : q.2 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q.2 0)]
      exact (sq_le_one_iff_abs_le_one (q.2 1)).mp h1
  refine ⟨⟨hq0, hq1.trans (by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)])⟩, ?_⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hnorm

private lemma region7C_compact : IsCompact region7C := by
  have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Fin 2 → ℝ) 1) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Fin 2 → ℝ) 1)
  have hclosed : IsClosed region7C := by
    have hc : Continuous fun q : ℝ × (Fin 2 → ℝ) => 1 - 2 * (q.2 0) ^ 2 - (q.2 1) ^ 2 := by
      fun_prop
    exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst hc)
  exact IsCompact.of_isClosed_subset hbox hclosed region7C_subset_box

private lemma integrableOn_region7C_integrand :
    IntegrableOn (fun q : ℝ × (Fin 2 → ℝ) => 6 * (q.2 0) ^ 2 + 3 * (q.2 1) ^ 2)
      region7C (volume : Measure (ℝ × (Fin 2 → ℝ))) := by
  have hcont : Continuous fun q : ℝ × (Fin 2 → ℝ) => 6 * (q.2 0) ^ 2 + 3 * (q.2 1) ^ 2 := by
    fun_prop
  exact hcont.continuousOn.integrableOn_compact region7C_compact

private lemma integral_region7C_eq_ellipse :
    (∫ q in region7C, 6 * (q.2 0) ^ 2 + 3 * (q.2 1) ^ 2) =
      ∫ u in ellipse7Pi, (1 - 2 * u 0 ^ 2 - u 1 ^ 2) * (6 * u 0 ^ 2 + 3 * u 1 ^ 2) := by
  let gU : (Fin 2 → ℝ) → ℝ := fun u => 6 * u 0 ^ 2 + 3 * u 1 ^ 2
  let g : ℝ × (Fin 2 → ℝ) → ℝ := fun q => gU q.2
  let F : ℝ × (Fin 2 → ℝ) → ℝ := region7C.indicator g
  have hIntF : Integrable F (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    (integrable_indicator_iff region7C_measurable).mpr integrableOn_region7C_integrand
  have hFubini : (∫ q : ℝ × (Fin 2 → ℝ), F q) =
      ∫ u : Fin 2 → ℝ, ∫ z : ℝ, F (z, u) := by
    exact integral_prod_symm (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin 2 → ℝ))) F hIntF
  let I : (Fin 2 → ℝ) → ℝ := fun u => ∫ z : ℝ, F (z, u)
  have h_inner : ∀ u : Fin 2 → ℝ, I u =
      ellipse7Pi.indicator (fun u => (1 - 2 * u 0 ^ 2 - u 1 ^ 2) * gU u) u := by
    intro u
    by_cases hu : u ∈ ellipse7Pi
    · have hheight : 0 ≤ 1 - 2 * u 0 ^ 2 - u 1 ^ 2 := by
        have hu' := hu
        simp only [ellipse7Pi, Set.mem_ofPred_eq] at hu'
        linarith
      have hfun : (fun z : ℝ => F (z, u)) =
          (Set.Icc (0 : ℝ) (1 - 2 * u 0 ^ 2 - u 1 ^ 2)).indicator (fun _ => gU u) := by
        funext z
        by_cases hz : z ∈ Set.Icc (0 : ℝ) (1 - 2 * u 0 ^ 2 - u 1 ^ 2)
        · have hmem : (z, u) ∈ region7C := by
            simp only [region7C, Set.mem_ofPred_eq]
            exact ⟨hz.1, hz.2⟩
          simp [F, g, hmem, Set.indicator_of_mem hz]
        · have hmem : (z, u) ∉ region7C := by
            intro h
            apply hz
            simp only [region7C, Set.mem_ofPred_eq] at h
            exact ⟨h.1, h.2⟩
          simp [F, g, hmem, Set.indicator_of_notMem hz]
      have hIeq : I u = (1 - 2 * u 0 ^ 2 - u 1 ^ 2) * gU u := by
        change (∫ z : ℝ, F (z, u)) = _
        rw [hfun, integral_indicator measurableSet_Icc]
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero]
        rw [max_eq_left hheight]
      rw [hIeq]
      simp [Set.indicator_of_mem hu]
    · have hheightneg : 1 - 2 * u 0 ^ 2 - u 1 ^ 2 < 0 := by
        have hu' := hu
        simp only [ellipse7Pi, Set.mem_ofPred_eq] at hu'
        linarith
      have hfun : (fun z : ℝ => F (z, u)) = fun _ => 0 := by
        funext z
        have hmem : (z, u) ∉ region7C := by
          intro h
          simp only [region7C, Set.mem_ofPred_eq] at h
          linarith [h.1, h.2]
        simp [F, Set.indicator_of_notMem hmem]
      have hIeq : I u = 0 := by
        change (∫ z : ℝ, F (z, u)) = _
        rw [hfun, integral_zero]
      rw [hIeq]
      simp [Set.indicator_of_notMem hu]
  have houter : (∫ q : ℝ × (Fin 2 → ℝ), F q) =
      ∫ u in ellipse7Pi, (1 - 2 * u 0 ^ 2 - u 1 ^ 2) * gU u := by
    rw [hFubini]
    have hzero : ∀ u ∉ ellipse7Pi, I u = 0 := by
      intro u hu
      rw [h_inner u]
      simp [Set.indicator_of_notMem hu]
    change (∫ u : Fin 2 → ℝ, I u) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := ellipse7Pi) (f := I) hzero]
    apply setIntegral_congr_fun ellipse7Pi_measurable
    intro u hu
    rw [h_inner u]
    simp [Set.indicator_of_mem hu]
  have hsetF : (∫ q in region7C, 6 * (q.2 0) ^ 2 + 3 * (q.2 1) ^ 2) =
      ∫ q : ℝ × (Fin 2 → ℝ), F q :=
    (integral_indicator region7C_measurable).symm
  rw [hsetF, houter]

private lemma disk7_compact : IsCompact disk7 := by
  have hclosed : IsClosed disk7 := by
    have hcont : Continuous fun u : Fin 2 → ℝ => u 0 ^ 2 + u 1 ^ 2 := by fun_prop
    exact isClosed_le hcont continuous_const
  have hsub : disk7 ⊆ Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
    intro u hu
    simp only [disk7, Set.mem_ofPred_eq] at hu
    have hnorm : ‖u‖ ≤ 1 := by
      have hsup : ‖u‖ = max |u 0| |u 1| := by
        rw [Pi.norm_def]
        have hfin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
        rw [hfin]
        simp [Finset.sup_insert, Finset.sup_singleton]
      rw [hsup]
      apply max_le
      · exact (sq_le_one_iff_abs_le_one (u 0)).mp (by nlinarith [sq_nonneg (u 1)])
      · exact (sq_le_one_iff_abs_le_one (u 1)).mp (by nlinarith [sq_nonneg (u 0)])
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
  exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin 2 → ℝ) 1) hclosed hsub

private lemma integrableOn_disk7_pow2 :
    IntegrableOn (fun u : Fin 2 → ℝ => u 0 ^ 2 + u 1 ^ 2) disk7
      (volume : Measure (Fin 2 → ℝ)) := by
  have hcont : Continuous fun u : Fin 2 → ℝ => u 0 ^ 2 + u 1 ^ 2 := by fun_prop
  exact hcont.continuousOn.integrableOn_compact disk7_compact

private lemma integrableOn_disk7_pow4 :
    IntegrableOn (fun u : Fin 2 → ℝ => (u 0 ^ 2 + u 1 ^ 2) ^ 2) disk7
      (volume : Measure (Fin 2 → ℝ)) := by
  have hcont : Continuous fun u : Fin 2 → ℝ => (u 0 ^ 2 + u 1 ^ 2) ^ 2 := by fun_prop
  exact hcont.continuousOn.integrableOn_compact disk7_compact

private lemma disk7_integral_r2_sub_r4 :
    (∫ u in disk7, ((u 0 ^ 2 + u 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2) ^ 2)) =
      Real.pi / 6 := by
  rw [MeasureTheory.integral_sub integrableOn_disk7_pow2 integrableOn_disk7_pow4]
  have h2 : (∫ u in disk7, (u 0 ^ 2 + u 1 ^ 2)) = Real.pi / 2 := by
    have h := disk7_integral_pow 1
    norm_num at h
    exact h
  have h4 : (∫ u in disk7, (u 0 ^ 2 + u 1 ^ 2) ^ 2) = Real.pi / 3 := by
    have h := disk7_integral_pow 2
    norm_num at h
    exact h
  rw [h2, h4]
  ring

private lemma flux_region7C :
    (∫ q in region7C, 6 * (q.2 0) ^ 2 + 3 * (q.2 1) ^ 2) =
      Real.sqrt 2 * Real.pi / 4 := by
  let h : (Fin 2 → ℝ) → ℝ := fun u =>
    (1 - 2 * u 0 ^ 2 - u 1 ^ 2) * (6 * u 0 ^ 2 + 3 * u 1 ^ 2)
  have hh : Measurable h := by
    have hcont : Continuous h := by fun_prop
    exact hcont.measurable
  have hell := ellipse_integral_eq h hh
  have hscale : ∀ u : Fin 2 → ℝ, h (scale7 u) =
      3 * ((u 0 ^ 2 + u 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2) ^ 2) := by
    intro u
    dsimp [h]
    rw [scale7_apply_0, scale7_apply_1]
    have hsqdiv : (u 0 / Real.sqrt 2) ^ 2 = u 0 ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsqdiv]
    ring
  have hscale_int : (∫ u in disk7, h (scale7 u)) =
      ∫ u in disk7, 3 * ((u 0 ^ 2 + u 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2) ^ 2) := by
    apply setIntegral_congr_fun disk7_measurable
    intro u _
    exact hscale u
  calc (∫ q in region7C, 6 * (q.2 0) ^ 2 + 3 * (q.2 1) ^ 2)
      = ∫ u in ellipse7Pi, h u := integral_region7C_eq_ellipse
    _ = (1 / Real.sqrt 2) * ∫ u in disk7, h (scale7 u) := hell
    _ = (1 / Real.sqrt 2) * ∫ u in disk7,
          3 * ((u 0 ^ 2 + u 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2) ^ 2) := by rw [hscale_int]
    _ = (1 / Real.sqrt 2) * (3 * Real.pi / 6) := by
        rw [show (∫ u in disk7, 3 * ((u 0 ^ 2 + u 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2) ^ 2)) =
            3 * ∫ u in disk7, ((u 0 ^ 2 + u 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2) ^ 2) from by
          rw [MeasureTheory.integral_const_mul]]
        rw [disk7_integral_r2_sub_r4]
        ring
    _ = Real.sqrt 2 * Real.pi / 4 := by
        have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hs2pos.ne']
        nlinarith [hs2sq]

private lemma div_flux_eq :
    (∫ p in region7, divF7 p) = Real.sqrt 2 * Real.pi / 4 := by
  have hdiv : (fun p : P3 => divF7 p) =
      fun p : P3 => 6 * (p 0) ^ 2 + 3 * (p 1) ^ 2 := by
    funext p
    exact divF7_eq p
  rw [hdiv]
  have hleft : (∫ p in region7, 6 * (p 0) ^ 2 + 3 * (p 1) ^ 2) =
      ∫ p in region7, 6 * ((e7 p).2 0) ^ 2 + 3 * ((e7 p).2 1) ^ 2 := by
    apply setIntegral_congr_fun region7_measurable
    intro p _
    dsimp only
    rw [e7_snd_0, e7_snd_1]
  rw [hleft]
  have h := e7_measurePreserving.setIntegral_preimage_emb e7.measurableEmbedding
    (fun q : ℝ × (Fin 2 → ℝ) => 6 * (q.2 0) ^ 2 + 3 * (q.2 1) ^ 2) region7C
  rw [preimage_region7C] at h
  exact h.trans flux_region7C

/-! ### 真实边界曲面积分计算 -/

private lemma tangentXTop7_eq (x y : ℝ) :
    tangentXTop7 x y = ![1, 0, -4 * x] := by
  ext i
  fin_cases i
  · change deriv (fun s : ℝ => s) x = 1
    exact (hasDerivAt_id x).deriv
  · change deriv (fun _ : ℝ => y) x = 0
    exact deriv_const x y
  · change deriv (fun s : ℝ => 1 - 2 * s ^ 2 - y ^ 2) x = -4 * x
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun s : ℝ => 1 - 2 * s ^ 2 - y ^ 2) (-4 * x) x := by
      have h := ((hasDerivAt_const x (1 : ℝ)).fun_sub (h1.const_mul 2)).fun_sub
        (hasDerivAt_const x (y ^ 2))
      convert h using 1
      ring
    exact h2.deriv

private lemma tangentYTop7_eq (x y : ℝ) :
    tangentYTop7 x y = ![0, 1, -2 * y] := by
  ext i
  fin_cases i
  · change deriv (fun _ : ℝ => x) y = 0
    exact deriv_const y x
  · change deriv (fun s : ℝ => s) y = 1
    exact (hasDerivAt_id y).deriv
  · change deriv (fun s : ℝ => 1 - 2 * x ^ 2 - s ^ 2) y = -2 * y
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have h2 : HasDerivAt (fun s : ℝ => 1 - 2 * x ^ 2 - s ^ 2) (-2 * y) y := by
      have h := (hasDerivAt_const y (1 - 2 * x ^ 2)).fun_sub h1
      convert h using 1
      ring
    exact h2.deriv

private lemma normalTop7_eq (x y : ℝ) :
    normalTop7 x y = ![4 * x, 2 * y, 1] := by
  unfold normalTop7 cross3
  rw [tangentXTop7_eq, tangentYTop7_eq]
  ext i
  fin_cases i <;> simp

private lemma tangentXBot7_eq (x y : ℝ) :
    tangentXBot7 x y = ![1, 0, 0] := by
  ext i
  fin_cases i
  · change deriv (fun s : ℝ => s) x = 1
    exact (hasDerivAt_id x).deriv
  · change deriv (fun _ : ℝ => y) x = 0
    exact deriv_const x y
  · change deriv (fun _ : ℝ => (0 : ℝ)) x = 0
    exact deriv_const x 0

private lemma tangentYBot7_eq (x y : ℝ) :
    tangentYBot7 x y = ![0, 1, 0] := by
  ext i
  fin_cases i
  · change deriv (fun _ : ℝ => x) y = 0
    exact deriv_const y x
  · change deriv (fun s : ℝ => s) y = 1
    exact (hasDerivAt_id y).deriv
  · change deriv (fun _ : ℝ => (0 : ℝ)) y = 0
    exact deriv_const y 0

private lemma normalBot7_eq (x y : ℝ) :
    normalBot7 x y = ![0, 0, -1] := by
  unfold normalBot7 cross3
  rw [tangentXBot7_eq, tangentYBot7_eq]
  ext i
  fin_cases i <;> simp

private noncomputable def polyTerm7 (p : ℝ × ℝ) : ℝ :=
  24 * p.1 ^ 2 * p.2 ^ 2 - 2 * p.2 ^ 2 * (1 - 2 * p.1 ^ 2 - p.2 ^ 2) ^ 2 +
    (1 - 2 * p.1 ^ 2 - p.2 ^ 2) ^ 3 / 3

private noncomputable def oddTerm7 (p : ℝ × ℝ) : ℝ :=
  4 * p.1 * Real.exp (p.2 ^ 2) *
    Real.cos (p.2 ^ 2 + (1 - 2 * p.1 ^ 2 - p.2 ^ 2) ^ 2)

private lemma dotTop7_eq (p : ℝ × ℝ) :
    dot3 (vecF7 (surfTop7 p.1 p.2)) (normalTop7 p.1 p.2) =
      (polyTerm7 p + oddTerm7 p) + Real.log (p.1 ^ 2 + p.2 ^ 2) := by
  rw [normalTop7_eq]
  unfold dot3 vecF7 surfTop7 polyTerm7 oddTerm7
  rw [Fin.sum_univ_three]
  simp
  ring

private lemma dotBot7_eq (p : ℝ × ℝ) :
    dot3 (vecF7 (surfBot7 p.1 p.2)) (normalBot7 p.1 p.2) =
      -Real.log (p.1 ^ 2 + p.2 ^ 2) := by
  rw [normalBot7_eq]
  unfold dot3 vecF7 surfBot7
  rw [Fin.sum_univ_three]
  simp

private lemma integrableOn_log_diskR :
    IntegrableOn (fun p : ℝ × ℝ => Real.log (p.1 ^ 2 + p.2 ^ 2)) diskR := by
  let g : ℝ × ℝ → ℝ := fun p => Real.log (p.1 ^ 2 + p.2 ^ 2)
  rw [← integrable_indicator_iff diskR_measurable]
  refine ⟨?_, ?_⟩
  · have hmeas : Measurable g := Real.measurable_log.comp (by fun_prop)
    exact (hmeas.indicator diskR_measurable).aestronglyMeasurable
  · change ∫⁻ p : ℝ × ℝ, ‖diskR.indicator g p‖ₑ < ⊤
    rw [← lintegral_comp_polarCoord_symm (fun p => ‖diskR.indicator g p‖ₑ)]
    let B : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
    have hBmeas : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioo
    have hbound : ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 • ‖diskR.indicator g (polarCoord.symm p)‖ₑ ≤
          B.indicator (fun _ => (2 : ENNReal)) p := by
      intro p hp
      rw [polarCoord_target] at hp
      have hr : 0 < p.1 := hp.1
      have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
        rw [polarCoord_symm_apply]
        nlinarith [Real.cos_sq_add_sin_sq p.2]
      by_cases hle : p.1 ≤ 1
      · have hmemD : polarCoord.symm p ∈ diskR := by
          dsimp [diskR]
          rw [hnorm]
          nlinarith [mul_le_mul_of_nonneg_left hle hr.le, sq_nonneg p.1]
        have hmemB : p ∈ B := ⟨⟨hr, hle⟩, hp.2⟩
        rw [Set.indicator_of_mem hmemD, Set.indicator_of_mem hmemB]
        change ENNReal.ofReal p.1 *
            ‖Real.log ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)‖ₑ ≤ 2
        rw [hnorm, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hr.le]
        have hreal : p.1 * |Real.log (p.1 ^ 2)| ≤ 2 := by
          rw [Real.log_pow]
          have hlog_nonpos : Real.log p.1 ≤ 0 := Real.log_nonpos hr.le hle
          have habs : |((2 : ℕ) : ℝ) * Real.log p.1| = 2 * (-Real.log p.1) := by
            push_cast
            rw [abs_of_nonpos (by linarith)]
            ring
          rw [habs]
          have hinv : Real.log (1 / p.1) ≤ 1 / p.1 - 1 :=
            Real.log_le_sub_one_of_pos (one_div_pos.mpr hr)
          have hlog_inv : Real.log (1 / p.1) = -Real.log p.1 := by
            rw [one_div, Real.log_inv]
          rw [hlog_inv] at hinv
          have hmul : p.1 * (-Real.log p.1) ≤ p.1 * (1 / p.1 - 1) :=
            mul_le_mul_of_nonneg_left hinv hr.le
          have hsimp : p.1 * (1 / p.1 - 1) = 1 - p.1 := by
            field_simp [hr.ne']
          linarith
        calc ENNReal.ofReal (p.1 * |Real.log (p.1 ^ 2)|)
            ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hreal
          _ = 2 := by norm_num
      · have hnotD : polarCoord.symm p ∉ diskR := by
          intro hmem
          dsimp [diskR] at hmem
          rw [hnorm] at hmem
          apply hle
          nlinarith [sq_nonneg (p.1 - 1), hr, hmem]
        rw [Set.indicator_of_notMem hnotD]
        simp
    calc ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • ‖diskR.indicator g (polarCoord.symm p)‖ₑ
        ≤ ∫⁻ p in polarCoord.target, B.indicator (fun _ => (2 : ENNReal)) p :=
          setLIntegral_mono' polarCoord.open_target.measurableSet hbound
      _ ≤ ∫⁻ p : ℝ × ℝ, B.indicator (fun _ => (2 : ENNReal)) p :=
          setLIntegral_le_lintegral _ _
      _ = 2 * volume B := by
          rw [lintegral_indicator hBmeas, setLIntegral_const]
      _ < ⊤ := by
          dsimp [B]
          rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
          exact ENNReal.mul_lt_top (by simp)
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private lemma integrableOn_log_ellipse7 :
    IntegrableOn (fun p : ℝ × ℝ => Real.log (p.1 ^ 2 + p.2 ^ 2)) ellipse7 :=
  integrableOn_log_diskR.mono_set ellipse7_subset_diskR

private lemma integrableOn_polyTerm7_ellipse7 :
    IntegrableOn polyTerm7 ellipse7 := by
  have hcont : Continuous polyTerm7 := by
    unfold polyTerm7
    fun_prop
  exact hcont.continuousOn.integrableOn_compact ellipse7_compact

private lemma integrableOn_oddTerm7_ellipse7 :
    IntegrableOn oddTerm7 ellipse7 := by
  have hcont : Continuous oddTerm7 := by
    unfold oddTerm7
    fun_prop
  exact hcont.continuousOn.integrableOn_compact ellipse7_compact

private lemma integral_oddTerm7_eq_zero :
    (∫ p in ellipse7, oddTerm7 p) = 0 := by
  have hInt : Integrable (ellipse7.indicator oddTerm7) (volume : Measure (ℝ × ℝ)) :=
    (integrable_indicator_iff ellipse7_measurable).mpr integrableOn_oddTerm7_ellipse7
  rw [← integral_indicator ellipse7_measurable]
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_symm _ hInt]
  have hinner : ∀ y : ℝ, (∫ x : ℝ, ellipse7.indicator oddTerm7 (x, y)) = 0 := by
    intro y
    by_cases hy : y ^ 2 ≤ 1
    · let a : ℝ := Real.sqrt ((1 - y ^ 2) / 2)
      have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
      have ha_sq : a ^ 2 = (1 - y ^ 2) / 2 := Real.sq_sqrt (by linarith)
      have hfun : (fun x : ℝ => ellipse7.indicator oddTerm7 (x, y)) =
          (Set.Icc (-a) a).indicator (fun x : ℝ => oddTerm7 (x, y)) := by
        funext x
        have hiff : (x, y) ∈ ellipse7 ↔ x ∈ Set.Icc (-a) a := by
          simp only [ellipse7, Set.mem_ofPred_eq, Set.mem_Icc]
          constructor
          · intro h
            have hx2 : x ^ 2 ≤ a ^ 2 := by linarith
            have habs : |x| ≤ a := by
              have h1 := Real.sqrt_le_sqrt hx2
              rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq ha_nonneg] at h1
              exact h1
            exact abs_le.mp habs
          · intro h
            have habs : |x| ≤ a := abs_le.mpr h
            have hx2 : x ^ 2 ≤ a ^ 2 := by
              have h1 : |x| ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [abs_nonneg x]) habs
              simpa [sq_abs] using h1
            linarith
        by_cases hx : x ∈ Set.Icc (-a) a
        · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (fun h => hx (hiff.mp h)), Set.indicator_of_notMem hx]
      rw [hfun, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
      have hcomp := intervalIntegral.integral_comp_neg (a := -a) (b := a)
        (fun x : ℝ => oddTerm7 (x, y))
      rw [neg_neg] at hcomp
      have hodd : (fun x : ℝ => oddTerm7 (-x, y)) = fun x : ℝ => -oddTerm7 (x, y) := by
        funext x
        unfold oddTerm7
        simp only [neg_sq]
        ring
      rw [hodd, intervalIntegral.integral_neg] at hcomp
      linarith
    · have hfun : (fun x : ℝ => ellipse7.indicator oddTerm7 (x, y)) = fun _ => 0 := by
        funext x
        have hnot : (x, y) ∉ ellipse7 := by
          intro h
          simp only [ellipse7, Set.mem_ofPred_eq] at h
          nlinarith [sq_nonneg x]
        rw [Set.indicator_of_notMem hnot]
      rw [hfun, integral_zero]
  simp [hinner]

private lemma integral_cos_sq_sin_sq :
    (∫ θ in Ioo (-Real.pi) Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ 2) = Real.pi / 4 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  let F : ℝ → ℝ := fun θ => θ / 8 - Real.sin (4 * θ) / 32
  have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt F (Real.cos θ ^ 2 * Real.sin θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun s : ℝ => s / 8) (1 / 8) θ := (hasDerivAt_id θ).div_const 8
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (4 * s) / 32) (Real.cos (4 * θ) * 4 / 32) θ := by
      have hmul : HasDerivAt (fun s : ℝ => 4 * s) 4 θ := by
        simpa using (hasDerivAt_id θ).const_mul 4
      exact ((Real.hasDerivAt_sin (4 * θ)).comp θ hmul).div_const 32
    have hsub := h1.fun_sub h2
    convert hsub using 1
    have hcos4 : Real.cos (4 * θ) = 1 - 2 * Real.sin (2 * θ) ^ 2 := by
      have h : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
      rw [h, Real.cos_two_mul']
      nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    rw [hcos4, hsin2]
    ring
  have hint : IntervalIntegrable (fun θ => Real.cos θ ^ 2 * Real.sin θ ^ 2)
      volume (-Real.pi) Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin4 : Real.sin (4 * Real.pi) = 0 := by
    simpa using Real.sin_nat_mul_pi 4
  have hsin4neg : Real.sin (4 * -Real.pi) = 0 := by
    rw [show 4 * -Real.pi = -(4 * Real.pi) by ring, Real.sin_neg, hsin4, neg_zero]
  dsimp [F]
  rw [hsin4, hsin4neg]
  ring

private lemma real_disk_integral_x2y2 :
    (∫ q in diskR, q.1 ^ 2 * q.2 ^ 2) = Real.pi / 24 := by
  let g : ℝ × ℝ → ℝ := fun q => q.1 ^ 2 * q.2 ^ 2
  have hstep1 : (∫ q in diskR, g q) = ∫ q : ℝ × ℝ, diskR.indicator g q :=
    (integral_indicator diskR_measurable).symm
  change (∫ q in diskR, g q) = Real.pi / 24
  rw [hstep1]
  rw [(integral_comp_polarCoord_symm (diskR.indicator g)).symm]
  have hEq : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • diskR.indicator g (polarCoord.symm p))
      (fun p : ℝ × ℝ => (if p.1 ≤ 1 then p.1 ^ 5 else 0) * (Real.cos p.2 ^ 2 * Real.sin p.2 ^ 2))
      polarCoord.target := by
    intro p hp
    change p.1 • diskR.indicator g (polarCoord.symm p) =
      (if p.1 ≤ 1 then p.1 ^ 5 else 0) * (Real.cos p.2 ^ 2 * Real.sin p.2 ^ 2)
    rw [polarCoord_target] at hp
    have hr : 0 < p.1 := hp.1
    have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have hmemS : polarCoord.symm p ∈ diskR ↔ p.1 ≤ 1 := by
      dsimp [diskR]
      rw [hnorm]
      constructor
      · intro h
        nlinarith [sq_nonneg (p.1 - 1), hr, h]
      · intro h
        nlinarith [mul_le_mul_of_nonneg_left h hr.le, sq_nonneg p.1]
    by_cases hle : p.1 ≤ 1
    · have hmem : polarCoord.symm p ∈ diskR := hmemS.mpr hle
      rw [Set.indicator_of_mem hmem]
      simp only [g, polarCoord_symm_apply, hle, ↓reduceIte, smul_eq_mul]
      ring
    · have hnot : polarCoord.symm p ∉ diskR := fun h => hle (hmemS.mp h)
      rw [Set.indicator_of_notMem hnot]
      simp [hle]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hEq, polarCoord_target]
  have hsep : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (if p.1 ≤ 1 then p.1 ^ 5 else 0) * (Real.cos p.2 ^ 2 * Real.sin p.2 ^ 2)) =
      (∫ r in Ioi (0 : ℝ), (if r ≤ 1 then r ^ 5 else 0)) *
        ∫ θ in Ioo (-Real.pi) Real.pi, (Real.cos θ ^ 2 * Real.sin θ ^ 2) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.setIntegral_prod_mul
      (fun r : ℝ => (if r ≤ 1 then r ^ 5 else 0))
      (fun θ : ℝ => Real.cos θ ^ 2 * Real.sin θ ^ 2)
      (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  rw [hsep, integral_cos_sq_sin_sq]
  have hr_int : (∫ r in Ioi (0 : ℝ), (if r ≤ 1 then r ^ 5 else 0)) = 1 / 6 := by
    have hind : (fun r : ℝ => if r ≤ 1 then r ^ 5 else 0) =
        (Iic 1).indicator (fun r : ℝ => r ^ 5) := by
      funext r; simp [Set.indicator]
    rw [hind, setIntegral_indicator measurableSet_Iic]
    have hinter : Ioi (0 : ℝ) ∩ Iic 1 = Ioc (0 : ℝ) 1 := by
      ext r
      simp [Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
    rw [hinter, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
    norm_num
  rw [hr_int]
  ring

private lemma real_disk_integral_y2_term :
    (∫ q in diskR, 2 * q.2 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2) =
      ∫ q in diskR, (q.1 ^ 2 + q.2 ^ 2) * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2 := by
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.measurePreserving_swap
  have hpre : (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)) ⁻¹' diskR = diskR := by
    ext q
    change q.2 ^ 2 + q.1 ^ 2 ≤ 1 ↔ q.1 ^ 2 + q.2 ^ 2 ≤ 1
    rw [add_comm]
  have hswap : (∫ q in diskR, q.1 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2) =
      ∫ q in diskR, q.2 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2 := by
    have h1 := hmp.setIntegral_preimage_emb
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
      (fun q : ℝ × ℝ => q.2 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2) diskR
    rw [hpre] at h1
    rw [← h1]
    apply setIntegral_congr_fun diskR_measurable
    intro q _
    change q.1 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2 =
      q.1 ^ 2 * (1 - (q.2 ^ 2 + q.1 ^ 2)) ^ 2
    ring
  have hint1 : IntegrableOn (fun q : ℝ × ℝ => q.1 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2) diskR :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact diskR_compact
  have hint2 : IntegrableOn (fun q : ℝ × ℝ => q.2 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2) diskR :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact diskR_compact
  have hadd : (∫ q in diskR, (q.1 ^ 2 + q.2 ^ 2) * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2) =
      (∫ q in diskR, q.1 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2) +
        ∫ q in diskR, q.2 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2 := by
    rw [← MeasureTheory.integral_add hint1 hint2]
    apply setIntegral_congr_fun diskR_measurable
    intro q _
    ring
  have hmul2 : (∫ q in diskR, 2 * q.2 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2) =
      2 * ∫ q in diskR, q.2 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun diskR_measurable
    intro q _
    ring
  rw [hmul2, hadd, hswap]
  ring

private lemma real_disk_integral_radial_cancel :
    (∫ q in diskR, ((1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 3 / 3 -
      (q.1 ^ 2 + q.2 ^ 2) * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2)) = 0 := by
  have hint : ∀ (c : ℝ) (k : ℕ),
      IntegrableOn (fun q : ℝ × ℝ => c * (q.1 ^ 2 + q.2 ^ 2) ^ k) diskR := fun c k =>
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact diskR_compact
  have hint01 : IntegrableOn (fun q : ℝ × ℝ =>
      (1 / 3 : ℝ) * (q.1 ^ 2 + q.2 ^ 2) ^ 0 + (-2 : ℝ) * (q.1 ^ 2 + q.2 ^ 2) ^ 1) diskR :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact diskR_compact
  have hint23 : IntegrableOn (fun q : ℝ × ℝ =>
      (3 : ℝ) * (q.1 ^ 2 + q.2 ^ 2) ^ 2 + (-4 / 3 : ℝ) * (q.1 ^ 2 + q.2 ^ 2) ^ 3) diskR :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact diskR_compact
  have hexpand : (fun q : ℝ × ℝ => (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 3 / 3 -
      (q.1 ^ 2 + q.2 ^ 2) * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2) =
      fun q : ℝ × ℝ =>
        ((1 / 3 : ℝ) * (q.1 ^ 2 + q.2 ^ 2) ^ 0 + (-2 : ℝ) * (q.1 ^ 2 + q.2 ^ 2) ^ 1) +
        ((3 : ℝ) * (q.1 ^ 2 + q.2 ^ 2) ^ 2 + (-4 / 3 : ℝ) * (q.1 ^ 2 + q.2 ^ 2) ^ 3) := by
    funext q
    ring
  rw [hexpand,
      MeasureTheory.integral_add hint01 hint23,
      MeasureTheory.integral_add (hint (1 / 3) 0) (hint (-2) 1),
      MeasureTheory.integral_add (hint 3 2) (hint (-4 / 3) 3),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      real_disk_integral_pow 0, real_disk_integral_pow 1,
      real_disk_integral_pow 2, real_disk_integral_pow 3]
  norm_num
  ring

private lemma integral_polyTerm7_ellipse7 :
    (∫ p in ellipse7, polyTerm7 p) = Real.sqrt 2 * Real.pi / 4 := by
  have hmeas : Measurable polyTerm7 := by
    have hcont : Continuous polyTerm7 := by
      unfold polyTerm7
      fun_prop
    exact hcont.measurable
  rw [ellipse7_integral_eq_diskR polyTerm7 hmeas]
  have hsimp : (fun q : ℝ × ℝ => polyTerm7 (q.1 / Real.sqrt 2, q.2)) =
      fun q : ℝ × ℝ =>
        12 * (q.1 ^ 2 * q.2 ^ 2) +
          ((1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 3 / 3 -
            2 * q.2 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2) := by
    funext q
    unfold polyTerm7
    have hsq : (q.1 / Real.sqrt 2) ^ 2 = q.1 ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only
    rw [hsq]
    ring
  rw [hsimp]
  have hintA : IntegrableOn (fun q : ℝ × ℝ => 12 * (q.1 ^ 2 * q.2 ^ 2)) diskR :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact diskR_compact
  have hintB : IntegrableOn (fun q : ℝ × ℝ =>
      (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 3 / 3 -
        2 * q.2 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2) diskR :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact diskR_compact
  have hintB1 : IntegrableOn (fun q : ℝ × ℝ => (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 3 / 3) diskR :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact diskR_compact
  have hintB2 : IntegrableOn
      (fun q : ℝ × ℝ => 2 * q.2 ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2) diskR :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact diskR_compact
  have hintB3 : IntegrableOn
      (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2) * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ 2) diskR :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact diskR_compact
  rw [MeasureTheory.integral_add hintA hintB,
      MeasureTheory.integral_sub hintB1 hintB2,
      real_disk_integral_y2_term,
      ← MeasureTheory.integral_sub hintB1 hintB3,
      real_disk_integral_radial_cancel,
      MeasureTheory.integral_const_mul,
      real_disk_integral_x2y2]
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs2pos.ne']
  rw [hs2sq]
  ring

private lemma boundary_flux_eq :
    boundaryFlux7 = Real.sqrt 2 * Real.pi / 4 := by
  unfold boundaryFlux7
  have htop_eq : (fun p : ℝ × ℝ => dot3 (vecF7 (surfTop7 p.1 p.2)) (normalTop7 p.1 p.2)) =
      fun p : ℝ × ℝ => (polyTerm7 p + oddTerm7 p) + Real.log (p.1 ^ 2 + p.2 ^ 2) := by
    funext p
    exact dotTop7_eq p
  have hbot_eq : (fun p : ℝ × ℝ => dot3 (vecF7 (surfBot7 p.1 p.2)) (normalBot7 p.1 p.2)) =
      fun p : ℝ × ℝ => -Real.log (p.1 ^ 2 + p.2 ^ 2) := by
    funext p
    exact dotBot7_eq p
  rw [htop_eq, hbot_eq]
  have hint_top : IntegrableOn
      (fun p : ℝ × ℝ => (polyTerm7 p + oddTerm7 p) + Real.log (p.1 ^ 2 + p.2 ^ 2)) ellipse7 :=
    (integrableOn_polyTerm7_ellipse7.add integrableOn_oddTerm7_ellipse7).add
      integrableOn_log_ellipse7
  have hint_bot : IntegrableOn (fun p : ℝ × ℝ => -Real.log (p.1 ^ 2 + p.2 ^ 2)) ellipse7 :=
    integrableOn_log_ellipse7.neg
  rw [← MeasureTheory.integral_add hint_top hint_bot]
  have hcancel : (fun p : ℝ × ℝ =>
      ((polyTerm7 p + oddTerm7 p) + Real.log (p.1 ^ 2 + p.2 ^ 2)) +
        -Real.log (p.1 ^ 2 + p.2 ^ 2)) =
      fun p : ℝ × ℝ => polyTerm7 p + oddTerm7 p := by
    funext p
    ring
  rw [hcancel,
      MeasureTheory.integral_add integrableOn_polyTerm7_ellipse7 integrableOn_oddTerm7_ellipse7,
      integral_polyTerm7_ellipse7, integral_oddTerm7_eq_zero, add_zero]

theorem p7 : p7_stmt :=
  ⟨boundary_flux_eq, div_flux_eq⟩

end

end awesome_exams.ma127.final.y2025_spring.p7
