module

public import awesome_exams.ma212.midterm.y2022_fall.p2_8.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_8

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

private noncomputable def g28 (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < x then Real.exp (-x) else 0)

private lemma measurable_g28 : Measurable g28 := by
  unfold g28
  exact Measurable.ennreal_ofReal
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)

private lemma gammaPDF11_ae_eq_g28 :
    (fun x : ℝ => gammaPDF 1 1 x) =ᵐ[volume] g28 := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with x hx
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · rw [gammaPDF_of_neg hxneg]
    unfold g28
    rw [if_neg (not_lt.mpr (le_of_lt hxneg))]
    simp
  · rw [gammaPDF_of_nonneg (le_of_lt hxpos)]
    unfold g28
    rw [if_pos hxpos]
    congr 1
    rw [Real.Gamma_one]
    have hxpow : x ^ ((1 : ℝ) - 1) = 1 := by
      rw [sub_self, Real.rpow_zero]
    rw [hxpow]
    norm_num

private lemma expMeasure_one_eq_density_g :
    expMeasure (1 : ℝ) = volume.withDensity g28 := by
  unfold expMeasure gammaMeasure
  exact withDensity_congr_ae gammaPDF11_ae_eq_g28

private lemma lintegral_g28 : ∫⁻ x : ℝ, g28 x = 1 := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have h : (expMeasure (1 : ℝ)) Set.univ = 1 := measure_univ
  rw [expMeasure_one_eq_density_g] at h
  rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

private lemma jointPDF28_eq_mul_g (A x y : ℝ) :
    ENNReal.ofReal (jointPDF28 A x y) =
      ENNReal.ofReal A * g28 x * g28 y := by
  by_cases hA : 0 ≤ A
  · by_cases hx : 0 < x
    · by_cases hy : 0 < y
      · have hxy : 0 < x ∧ 0 < y := ⟨hx, hy⟩
        unfold jointPDF28 g28
        rw [if_pos hxy, if_pos hx, if_pos hy, ENNReal.ofReal_mul hA]
        rw [mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg (-x))]
        congr 1
        rw [← Real.exp_add]
        congr 1
        ring
      · have hxy : ¬ (0 < x ∧ 0 < y) := fun h => hy h.2
        unfold jointPDF28 g28
        rw [if_neg hxy, if_pos hx, if_neg (not_lt.mpr (le_of_not_gt hy))]
        simp
    · have hxy : ¬ (0 < x ∧ 0 < y) := fun h => hx h.1
      unfold jointPDF28 g28
      rw [if_neg hxy, if_neg (not_lt.mpr (le_of_not_gt hx))]
      simp
  · have hAneg : A < 0 := lt_of_not_ge hA
    have hofA : ENNReal.ofReal A = 0 := ENNReal.ofReal_of_nonpos (le_of_lt hAneg)
    rw [hofA, zero_mul, zero_mul]
    unfold jointPDF28
    by_cases hxy : 0 < x ∧ 0 < y
    · rw [if_pos hxy]
      have hneg : A * Real.exp (-(x + y)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt hAneg) (Real.exp_pos _).le
      exact ENNReal.ofReal_of_nonpos hneg
    · rw [if_neg hxy]
      simp

private lemma jointMeasure28_eq_withDensity (A : ℝ) :
    jointMeasure28 A = (volume.prod volume).withDensity
      (fun z : ℝ × ℝ => ENNReal.ofReal A * g28 z.1 * g28 z.2) := by
  unfold jointMeasure28
  rw [Measure.volume_eq_prod ℝ ℝ]
  congr 1
  funext z
  exact jointPDF28_eq_mul_g A z.1 z.2

private lemma jointMeasure28_total (A : ℝ) :
    jointMeasure28 A Set.univ = ENNReal.ofReal A := by
  rw [jointMeasure28_eq_withDensity A, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hg : Measurable g28 := measurable_g28
  have hf : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal A * g28 z.1 * g28 z.2) :=
    (measurable_const.mul (hg.comp measurable_fst)).mul (hg.comp measurable_snd)
  rw [lintegral_prod _ hf.aemeasurable]
  have hstep : ∀ x : ℝ,
      ∫⁻ y : ℝ, ENNReal.ofReal A * g28 x * g28 y = ENNReal.ofReal A * g28 x := by
    intro x
    rw [lintegral_const_mul (ENNReal.ofReal A * g28 x) hg, lintegral_g28, mul_one]
  simp_rw [hstep]
  rw [lintegral_const_mul (ENNReal.ofReal A) hg, lintegral_g28, mul_one]

private lemma jointMeasure28_isProb_iff (A : ℝ) :
    IsProbabilityMeasure (jointMeasure28 A) ↔ A = 1 := by
  rw [isProbabilityMeasure_iff, jointMeasure28_total]
  exact ENNReal.ofReal_eq_one

private lemma expMeasure_one_singleton (y : ℝ) :
    (expMeasure (1 : ℝ)) ({y} : Set ℝ) = 0 := by
  rw [expMeasure_one_eq_density_g, withDensity_apply _ (measurableSet_singleton y)]
  have hrestrict : (volume : Measure ℝ).restrict ({y} : Set ℝ) = 0 := by
    rw [Measure.restrict_singleton, Real.volume_singleton, zero_smul]
  rw [hrestrict, lintegral_zero_measure]

private lemma expPair28_prob : IsProbabilityMeasure expPair28 := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  unfold expPair28
  infer_instance

private lemma jointMeasure28_one_eq_expPair28 :
    jointMeasure28 (1 : ℝ) = expPair28 := by
  rw [jointMeasure28_eq_withDensity (1 : ℝ)]
  unfold expPair28
  simp_rw [expMeasure_one_eq_density_g]
  rw [prod_withDensity measurable_g28 measurable_g28]
  congr 1
  funext z
  simp

private lemma expPair28_diag_zero :
    expPair28 {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  unfold expPair28
  change (expMeasure (1 : ℝ)).prod (expMeasure (1 : ℝ)) (Set.diagonal ℝ) = 0
  rw [Measure.prod_apply measurableSet_diagonal]
  have hpre : ∀ x : ℝ, Prod.mk x ⁻¹' (Set.diagonal ℝ) = ({x} : Set ℝ) := by
    intro x
    ext y
    simp only [Set.mem_preimage, Set.mem_diagonal_iff, Set.mem_singleton_iff]
    exact eq_comm
  simp_rw [hpre, expMeasure_one_singleton]
  simp

private lemma expPair28_swap_measure :
    Measure.map Prod.swap expPair28 = expPair28 := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  unfold expPair28
  simpa using Measure.prod_swap (μ := expMeasure (1 : ℝ)) (ν := expMeasure (1 : ℝ))

theorem p2_8 : p2_8_stmt := by
  haveI : IsProbabilityMeasure expPair28 := expPair28_prob
  refine ⟨jointMeasure28_isProb_iff, expPair28_prob, jointMeasure28_one_eq_expPair28, ?_⟩
  let A : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let B : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hAmeas : MeasurableSet A := measurableSet_lt measurable_fst measurable_snd
  have hBmeas : MeasurableSet B := measurableSet_lt measurable_snd measurable_fst
  have hDmeas : MeasurableSet D := measurableSet_diagonal
  have hDzero : expPair28.real D = 0 := by
    rw [measureReal_def, expPair28_diag_zero]
    simp
  have hAB : A ∪ B = Dᶜ := by
    ext p
    simp only [A, B, D, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · intro heq
        linarith
      · intro heq
        linarith
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Set.mem_ofPred_eq] at hpA hpB
    linarith
  have hrealAB : expPair28.real (A ∪ B) = 1 := by
    rw [hAB]
    have hcompl := measureReal_compl (μ := expPair28) hDmeas
    rw [probReal_univ, hDzero] at hcompl
    linarith
  have hunion : expPair28.real (A ∪ B) = expPair28.real A + expPair28.real B :=
    measureReal_union hdisj hBmeas
  have hsymm : expPair28.real B = expPair28.real A := by
    have hBpre : B = Prod.swap ⁻¹' A := by
      ext p
      simp only [B, A, Set.mem_preimage, Set.mem_ofPred_eq]
      rfl
    calc expPair28.real B
        = expPair28.real (Prod.swap ⁻¹' A) := by rw [hBpre]
      _ = (Measure.map Prod.swap expPair28).real A := by
          rw [map_measureReal_apply measurable_swap hAmeas]
      _ = expPair28.real A := by rw [expPair28_swap_measure]
  have hA : expPair28.real A = 1 / 2 := by linarith
  exact hA

end

end awesome_exams.ma212.midterm.y2022_fall.p2_8
