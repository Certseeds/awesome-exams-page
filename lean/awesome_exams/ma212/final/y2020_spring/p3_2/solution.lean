module

public import awesome_exams.ma212.final.y2020_spring.p3_2.statement
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false

namespace awesome_exams.ma212.final.y2020_spring.p3_2

public section

open MeasureTheory
open scoped ENNReal

private lemma jointDensity32_nonneg (p : ℝ × ℝ) : 0 ≤ jointDensity32 p := by
  unfold jointDensity32
  split_ifs with h
  · have h2 : 0 < p.2 := h.2.2.1
    positivity
  · exact le_rfl

set_option linter.flexible false in
private lemma marginalXDensity32_nonneg (x : ℝ) : 0 ≤ marginalXDensity32 x := by
  unfold marginalXDensity32
  split_ifs
  · positivity
  · exact le_rfl

set_option linter.flexible false in
private lemma marginalYDensity32_nonneg (y : ℝ) : 0 ≤ marginalYDensity32 y := by
  unfold marginalYDensity32
  split_ifs with h
  · have hy0 : 0 < y := h.1
    have hy1 : y < 1 := h.2
    nlinarith [hy0, hy1]
  · exact le_rfl

set_option linter.flexible false in
private lemma inner_fst32 (u : ℝ) :
    (∫ v : ℝ, jointDensity32 (u, v) ∂volume) = marginalXDensity32 u := by
  by_cases hu : 0 < u ∧ u < 2
  · have hfun : (fun v : ℝ => jointDensity32 (u, v)) =
        (Set.Ioo (0 : ℝ) (u / 2)).indicator (fun v => 3 * v) := by
      funext v
      unfold jointDensity32
      by_cases hv : 0 < v ∧ v < u / 2
      · have hmem : v ∈ Set.Ioo (0 : ℝ) (u / 2) := hv
        rw [if_pos ⟨hu.1, hu.2, hv.1, hv.2⟩, Set.indicator_of_mem hmem]
      · have hnot : v ∉ Set.Ioo (0 : ℝ) (u / 2) := by simpa [Set.mem_Ioo] using hv
        have hcond : ¬ (0 < u ∧ u < 2 ∧ 0 < v ∧ v < u / 2) := by tauto
        rw [if_neg hcond, Set.indicator_of_notMem hnot]
    rw [hfun, integral_indicator measurableSet_Ioo]
    have hconv : (∫ v in Set.Ioo (0 : ℝ) (u / 2), 3 * v ∂volume) =
        ∫ v in (0 : ℝ)..(u / 2), 3 * v := by
      calc
        (∫ v in Set.Ioo (0 : ℝ) (u / 2), 3 * v ∂volume)
            = ∫ v in Set.Ioc (0 : ℝ) (u / 2), 3 * v ∂volume :=
          (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
        _ = ∫ v in (0 : ℝ)..(u / 2), 3 * v :=
          (intervalIntegral.integral_of_le (le_of_lt (half_pos hu.1))).symm
    rw [hconv, intervalIntegral.integral_const_mul]
    rw [show (fun v : ℝ => v) = fun v : ℝ => v ^ 1 by funext v; ring]
    rw [integral_pow 1]
    unfold marginalXDensity32
    rw [if_pos hu]
    ring
  · have hfun : (fun v : ℝ => jointDensity32 (u, v)) = fun _ => (0 : ℝ) := by
      funext v
      unfold jointDensity32
      rw [if_neg]
      intro h
      exact hu ⟨h.1, h.2.1⟩
    rw [hfun]
    simp
    unfold marginalXDensity32
    rw [if_neg hu]

set_option linter.flexible false in
private lemma inner_snd32 (v : ℝ) :
    (∫ u : ℝ, jointDensity32 (u, v) ∂volume) = marginalYDensity32 v := by
  by_cases hv : 0 < v ∧ v < 1
  · have hfun : (fun u : ℝ => jointDensity32 (u, v)) =
        (Set.Ioo (2 * v) 2).indicator (fun _ => 3 * v) := by
      funext u
      unfold jointDensity32
      by_cases hu : u ∈ Set.Ioo (2 * v) 2
      · have hu0 : 2 * v < u := hu.1
        have hu2 : u < 2 := hu.2
        have hcond : 0 < u ∧ u < 2 ∧ 0 < v ∧ v < u / 2 := by
          refine ⟨by linarith [hv.1, hu0], hu2, hv.1, ?_⟩
          linarith [hu0]
        rw [if_pos hcond, Set.indicator_of_mem hu]
      · have hnot : ¬ (0 < u ∧ u < 2 ∧ 0 < v ∧ v < u / 2) := by
          intro h
          apply hu
          refine ⟨?_, h.2.1⟩
          linarith [h.2.2.2]
        rw [if_neg hnot, Set.indicator_of_notMem hu]
    rw [hfun, integral_indicator measurableSet_Ioo]
    have hconv : (∫ u in Set.Ioo (2 * v) 2, 3 * v ∂volume) =
        ∫ u in (2 * v)..2, 3 * v := by
      calc
        (∫ u in Set.Ioo (2 * v) 2, 3 * v ∂volume)
            = ∫ u in Set.Ioc (2 * v) 2, 3 * v ∂volume :=
          (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
        _ = ∫ u in (2 * v)..2, 3 * v :=
          (intervalIntegral.integral_of_le (by linarith [hv.2])).symm
    rw [hconv]
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    unfold marginalYDensity32
    rw [if_pos hv]
    ring
  · have hfun : (fun u : ℝ => jointDensity32 (u, v)) = fun _ => (0 : ℝ) := by
      funext u
      unfold jointDensity32
      rw [if_neg]
      intro h
      apply hv
      refine ⟨h.2.2.1, ?_⟩
      have hu2 : u < 2 := h.2.1
      linarith [h.2.2.2]
    rw [hfun]
    simp
    unfold marginalYDensity32
    rw [if_neg hv]

private lemma measurable_jointDensity32 : Measurable jointDensity32 := by
  unfold jointDensity32
  apply Measurable.ite ?_ ?_ measurable_const
  · measurability
  · fun_prop

set_option linter.flexible false in
private lemma measurable_marginalXDensity32 : Measurable marginalXDensity32 := by
  unfold marginalXDensity32
  apply Measurable.ite ?_ ?_ measurable_const
  · measurability
  · fun_prop

set_option linter.flexible false in
private lemma measurable_marginalYDensity32 : Measurable marginalYDensity32 := by
  unfold marginalYDensity32
  apply Measurable.ite ?_ ?_ measurable_const
  · measurability
  · fun_prop

private lemma integrable_jointDensity32 :
    Integrable jointDensity32 (volume.prod volume) := by
  let R : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1
  have hRmeas : MeasurableSet R := by
    dsimp [R]; measurability
  have hvolR : (volume.prod volume) R < ⊤ := by
    dsimp [R]
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  have hIntR : IntegrableOn jointDensity32 R (volume.prod volume) := by
    refine MeasureTheory.IntegrableOn.of_bound hvolR ?_ 3 ?_
    · exact measurable_jointDensity32.aestronglyMeasurable
    · apply ae_of_all
      intro p
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · unfold jointDensity32
        split_ifs with h
        · linarith [h.2.2.1]
        · norm_num
      · unfold jointDensity32
        split_ifs with h
        · have hx2 : p.1 < 2 := h.2.1
          have hy : p.2 < p.1 / 2 := h.2.2.2
          have hy1 : p.2 < 1 := by linarith
          linarith [h.2.2.1]
        · norm_num
  have hEqInd : jointDensity32 = R.indicator jointDensity32 := by
    funext p
    by_cases hp : p ∈ R
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]
      unfold jointDensity32
      rw [if_neg]
      intro h
      apply hp
      dsimp [R]
      constructor
      · exact ⟨le_of_lt h.1, le_of_lt h.2.1⟩
      · exact ⟨le_of_lt h.2.2.1, by linarith [h.2.2.2, h.2.1]⟩
  rw [hEqInd]
  exact (integrable_indicator_iff hRmeas).2 hIntR

set_option linter.flexible false in
private lemma integrable_marginalXDensity32 :
    Integrable marginalXDensity32 volume := by
  let R : Set ℝ := Set.Icc (0 : ℝ) 2
  have hRmeas : MeasurableSet R := measurableSet_Icc
  have hvolR : volume R < ⊤ := by
    dsimp [R]; rw [Real.volume_Icc]; norm_num
  have hIntR : IntegrableOn marginalXDensity32 R volume := by
    refine MeasureTheory.IntegrableOn.of_bound hvolR ?_ 2 ?_
    · exact measurable_marginalXDensity32.aestronglyMeasurable
    · apply ae_of_all
      intro x
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · unfold marginalXDensity32
        split_ifs with h
        · have hnonneg : 0 ≤ 3 * x ^ 2 / 8 := by positivity
          linarith
        · norm_num
      · unfold marginalXDensity32
        split_ifs with h
        · have hx0 : 0 < x := h.1
          have hx2 : x < 2 := h.2
          nlinarith [hx0, hx2]
        · norm_num
  have hEqInd : marginalXDensity32 = R.indicator marginalXDensity32 := by
    funext x
    by_cases hx : x ∈ R
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      unfold marginalXDensity32
      rw [if_neg]
      intro h
      apply hx
      exact ⟨le_of_lt h.1, le_of_lt h.2⟩
  rw [hEqInd]
  exact (integrable_indicator_iff hRmeas).2 hIntR

set_option linter.flexible false in
private lemma integrable_marginalYDensity32 :
    Integrable marginalYDensity32 volume := by
  let R : Set ℝ := Set.Icc (0 : ℝ) 1
  have hRmeas : MeasurableSet R := measurableSet_Icc
  have hvolR : volume R < ⊤ := by
    dsimp [R]; rw [Real.volume_Icc]; norm_num
  have hIntR : IntegrableOn marginalYDensity32 R volume := by
    refine MeasureTheory.IntegrableOn.of_bound hvolR ?_ 2 ?_
    · exact measurable_marginalYDensity32.aestronglyMeasurable
    · apply ae_of_all
      intro y
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · unfold marginalYDensity32
        split_ifs with h
        · have hy0 : 0 < y := h.1
          have hy1 : y < 1 := h.2
          have hprod : 0 ≤ 6 * y * (1 - y) := by nlinarith
          linarith
        · norm_num
      · unfold marginalYDensity32
        split_ifs with h
        · have hy0 : 0 < y := h.1
          have hy1 : y < 1 := h.2
          have hsq := sq_nonneg (y - 1 / 2)
          nlinarith [hy0, hy1, hsq]
        · norm_num
  have hEqInd : marginalYDensity32 = R.indicator marginalYDensity32 := by
    funext y
    by_cases hy : y ∈ R
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      unfold marginalYDensity32
      rw [if_neg]
      intro h
      apply hy
      exact ⟨le_of_lt h.1, le_of_lt h.2⟩
  rw [hEqInd]
  exact (integrable_indicator_iff hRmeas).2 hIntR

private lemma withDensity_apply_eq_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg_nn : ∀ a, 0 ≤ g a) {s : Set α}
    (hs : MeasurableSet s) (hint : IntegrableOn g s μ) :
    (μ.withDensity (fun a => ENNReal.ofReal (g a))) s =
      ENNReal.ofReal (∫ a in s, g a ∂μ) := by
  rw [withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal (μ := μ.restrict s) hint
    (ae_of_all _ hg_nn)).symm

set_option linter.flexible false in
private lemma marginalXDensity32_eq_indicator :
    marginalXDensity32 = (Set.Ioo (0 : ℝ) 2).indicator (fun x => 3 * x ^ 2 / 8) := by
  funext x
  unfold marginalXDensity32
  by_cases hx : 0 < x ∧ x < 2
  · have hmem : x ∈ Set.Ioo (0 : ℝ) 2 := hx
    rw [if_pos hx, Set.indicator_of_mem hmem]
  · have hnot : x ∉ Set.Ioo (0 : ℝ) 2 := by simpa [Set.mem_Ioo] using hx
    rw [if_neg hx, Set.indicator_of_notMem hnot]

private lemma integral_marginalXDensity32 :
    ∫ x : ℝ, marginalXDensity32 x ∂volume = 1 := by
  rw [marginalXDensity32_eq_indicator]
  rw [integral_indicator measurableSet_Ioo]
  have hconv : (∫ x in Set.Ioo (0 : ℝ) 2, 3 * x ^ 2 / 8 ∂volume) =
      ∫ x in (0 : ℝ)..2, 3 * x ^ 2 / 8 := by
    calc
      (∫ x in Set.Ioo (0 : ℝ) 2, 3 * x ^ 2 / 8 ∂volume)
          = ∫ x in Set.Ioc (0 : ℝ) 2, 3 * x ^ 2 / 8 ∂volume :=
        (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
      _ = ∫ x in (0 : ℝ)..2, 3 * x ^ 2 / 8 :=
        (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)).symm
  rw [hconv]
  rw [show (fun x : ℝ => 3 * x ^ 2 / 8) = fun x : ℝ => (3 / 8 : ℝ) * x ^ 2 by
    funext x; ring]
  rw [intervalIntegral.integral_const_mul]
  rw [integral_pow 2]
  norm_num

private lemma jointMeasure32_prob : IsProbabilityMeasure jointMeasure32 := by
  constructor
  unfold jointMeasure32
  rw [withDensity_apply_eq_ofReal jointDensity32_nonneg MeasurableSet.univ
    integrable_jointDensity32.integrableOn]
  rw [show (∫ p in Set.univ, jointDensity32 p ∂(volume.prod volume)) =
      ∫ p, jointDensity32 p ∂(volume.prod volume) by simp]
  rw [integral_prod jointDensity32 integrable_jointDensity32]
  simp_rw [inner_fst32]
  rw [integral_marginalXDensity32]
  norm_num

private lemma map_fst_eq_marginalX :
    jointMeasure32.map Prod.fst = marginalXMeasure32 := by
  refine Measure.ext (fun A hA => ?_)
  rw [MeasureTheory.Measure.map_apply measurable_fst hA]
  unfold jointMeasure32 marginalXMeasure32
  have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set ℝ) := by ext p; simp
  rw [hpre]
  rw [withDensity_apply_eq_ofReal jointDensity32_nonneg (hA.prod MeasurableSet.univ)
    integrable_jointDensity32.integrableOn]
  rw [withDensity_apply_eq_ofReal marginalXDensity32_nonneg hA
    integrable_marginalXDensity32.integrableOn]
  congr 1
  rw [setIntegral_prod _ integrable_jointDensity32.integrableOn]
  simp_rw [Measure.restrict_univ]
  simp_rw [inner_fst32]

private lemma integrable_swap_jointDensity32 :
    Integrable (fun z : ℝ × ℝ => jointDensity32 z.swap) (volume.prod volume) := by
  have hmp : MeasurePreserving (Prod.swap : (ℝ × ℝ) → (ℝ × ℝ))
      (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have hcomp := hmp.integrable_comp measurable_jointDensity32.aestronglyMeasurable
  simpa [Function.comp_def] using hcomp.mpr integrable_jointDensity32

private lemma map_snd_eq_marginalY :
    jointMeasure32.map Prod.snd = marginalYMeasure32 := by
  refine Measure.ext (fun B hB => ?_)
  rw [MeasureTheory.Measure.map_apply measurable_snd hB]
  unfold jointMeasure32 marginalYMeasure32
  have hpre : Prod.snd ⁻¹' B = (Set.univ : Set ℝ) ×ˢ B := by ext p; simp
  rw [hpre]
  rw [withDensity_apply_eq_ofReal jointDensity32_nonneg (MeasurableSet.univ.prod hB)
    integrable_jointDensity32.integrableOn]
  rw [withDensity_apply_eq_ofReal marginalYDensity32_nonneg hB
    integrable_marginalYDensity32.integrableOn]
  congr 1
  rw [← MeasureTheory.setIntegral_prod_swap (s := Set.univ) (t := B) (f := jointDensity32)]
  rw [setIntegral_prod (fun z : ℝ × ℝ => jointDensity32 z.swap)
    integrable_swap_jointDensity32.integrableOn]
  simp_rw [Measure.restrict_univ]
  change (∫ x : ℝ in B, ∫ y : ℝ, jointDensity32 (y, x) ∂volume) =
    ∫ a : ℝ in B, marginalYDensity32 a ∂volume
  simp_rw [inner_snd32]

theorem p3_2 : p3_2_stmt := by
  refine ⟨jointMeasure32_prob, map_fst_eq_marginalX, map_snd_eq_marginalY⟩

end

end awesome_exams.ma212.final.y2020_spring.p3_2
