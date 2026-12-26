module

public import awesome_exams.ma212.midterm.y2022_fall.p1_4.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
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

namespace awesome_exams.ma212.midterm.y2022_fall.p1_4

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma uniform25_prob : IsProbabilityMeasure uniform25_14 := by
  rw [isProbabilityMeasure_iff_real]
  unfold uniform25_14
  rw [measureReal_ennreal_smul_apply, measureReal_restrict_apply_univ]
  simp only [measureReal_def, Real.volume_Ico, sub_zero]
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5 - 2)]
  norm_num

private lemma uniform25_real_Iio4 : uniform25_14.real (Set.Iio (4 : ℝ)) = 2 / 3 := by
  unfold uniform25_14
  rw [measureReal_ennreal_smul_apply, measureReal_restrict_apply measurableSet_Iio]
  have hset : Set.Iio (4 : ℝ) ∩ Set.Ico (2 : ℝ) 5 = Set.Ico (2 : ℝ) 4 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨hx4, _, hx5⟩
      exact ⟨by linarith, hx4⟩
    · rintro ⟨hx2, hx4⟩
      exact ⟨hx4, hx2, by linarith⟩
  rw [hset, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hvol : volume.real (Set.Ico (2 : ℝ) 4) = 2 := by
    rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hvol]
  norm_num

private lemma uniform25_real_Ici4 : uniform25_14.real (Set.Ici (4 : ℝ)) = 1 / 3 := by
  unfold uniform25_14
  rw [measureReal_ennreal_smul_apply, measureReal_restrict_apply measurableSet_Ici]
  have hset : Set.Ici (4 : ℝ) ∩ Set.Ico (2 : ℝ) 5 = Set.Ico (4 : ℝ) 5 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
    constructor
    · rintro ⟨hx4, _, hx5⟩
      exact ⟨hx4, hx5⟩
    · rintro ⟨hx4, hx5⟩
      exact ⟨hx4, by linarith, hx5⟩
  rw [hset, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hvol : volume.real (Set.Ico (4 : ℝ) 5) = 1 := by
    rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hvol]
  norm_num

private lemma sample3_14_prob : IsProbabilityMeasure sample3_14 := by
  haveI : IsProbabilityMeasure uniform25_14 := uniform25_prob
  unfold sample3_14
  infer_instance

private lemma pi_real_pi (s : Fin 3 → Set ℝ) :
    (Measure.pi (fun _ : Fin 3 => uniform25_14)).real (Set.pi Set.univ s) =
      ∏ i : Fin 3, uniform25_14.real (s i) := by
  haveI : IsProbabilityMeasure uniform25_14 := uniform25_prob
  haveI : SigmaFinite uniform25_14 := inferInstance
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [measureReal_def]

private def Box14 (S : Finset (Fin 3)) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun i => if i ∈ S then Set.Iio (4 : ℝ) else Set.Ici (4 : ℝ)

private lemma box14_mem_iff (S : Finset (Fin 3)) (x : Fin 3 → ℝ) :
    x ∈ Box14 S ↔ ∀ i : Fin 3, (i ∈ S → x i < 4) ∧ (i ∉ S → 4 ≤ x i) := by
  unfold Box14
  rw [Set.mem_pi]
  simp only [Set.mem_univ, true_implies]
  constructor
  · intro h i
    constructor
    · intro hi
      have := h i
      simpa [hi] using this
    · intro hi
      have := h i
      simpa [hi] using this
  · intro h i
    by_cases hi : i ∈ S
    · simp [hi, (h i).1 hi]
    · simp [hi, (h i).2 hi]

private lemma box14_measurable (S : Finset (Fin 3)) : MeasurableSet (Box14 S) := by
  unfold Box14
  apply MeasurableSet.pi Set.countable_univ
  intro i _
  by_cases hi : i ∈ S
  · simp [hi, measurableSet_Iio]
  · simp [hi, measurableSet_Ici]

private lemma sample3_14_real_box (S : Finset (Fin 3)) :
    sample3_14.real (Box14 S) =
      ∏ i : Fin 3, (if i ∈ S then (2 / 3 : ℝ) else (1 / 3 : ℝ)) := by
  unfold sample3_14 Box14
  rw [pi_real_pi]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp [hi, uniform25_real_Iio4]
  · simp [hi, uniform25_real_Ici4]

private def subs14 : Finset (Finset (Fin 3)) :=
  (Finset.univ : Finset (Finset (Fin 3))).filter (fun S => 2 ≤ S.card)

private lemma subs14_eq :
    subs14 = ({ {0, 1}, {0, 2}, {1, 2}, {0, 1, 2} } : Finset (Finset (Fin 3))) := by
  decide

private lemma box14_disjoint {S T : Finset (Fin 3)} (x : Fin 3 → ℝ)
    (hxS : x ∈ Box14 S) (hxT : x ∈ Box14 T) : S = T := by
  have hS := (box14_mem_iff S x).mp hxS
  have hT := (box14_mem_iff T x).mp hxT
  apply Finset.ext
  intro i
  by_cases hiS : i ∈ S
  · have hlt : x i < 4 := (hS i).1 hiS
    have hiT : i ∈ T := by
      by_contra hiT
      have hge : 4 ≤ x i := (hT i).2 hiT
      linarith
    exact ⟨fun _ => hiT, fun _ => hiS⟩
  · have hge : 4 ≤ x i := (hS i).2 hiS
    have hiT : i ∉ T := by
      intro hiT
      have hlt : x i < 4 := (hT i).1 hiT
      linarith
    exact ⟨fun h => absurd h hiS, fun h => absurd h hiT⟩

private lemma event14_eq :
    {x : Fin 3 → ℝ | 2 ≤ countLess4_14 x} =
      ⋃ S ∈ subs14, Box14 S := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    let S : Finset (Fin 3) := Finset.univ.filter (fun i => x i < 4)
    have hScard : countLess4_14 x = S.card := rfl
    refine ⟨S, ?_, ?_⟩
    · simp only [subs14, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · apply (box14_mem_iff S x).mpr
      intro i
      constructor
      · intro hi
        exact (Finset.mem_filter.mp hi).2
      · intro hi
        have hnot : ¬ x i < 4 := by
          intro hlt
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        exact le_of_not_gt hnot
  · rintro ⟨S, hS, hxS⟩
    have hcount : countLess4_14 x = S.card := by
      unfold countLess4_14
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hb := (box14_mem_iff S x).mp hxS i
      constructor
      · intro hlt
        by_contra hi
        have hge : 4 ≤ x i := hb.2 hi
        linarith
      · intro hi
        exact hb.1 hi
    have hS2 : 2 ≤ S.card := by
      simpa [subs14] using hS
    omega

theorem p1_4 : p1_4_stmt := by
  haveI : IsProbabilityMeasure uniform25_14 := uniform25_prob
  haveI : IsProbabilityMeasure sample3_14 := sample3_14_prob
  refine ⟨uniform25_prob, sample3_14_prob, uniform25_real_Iio4, ?_⟩
  rw [event14_eq]
  have hpair : ((subs14 : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))).PairwiseDisjoint
      Box14 := by
    rw [Set.pairwiseDisjoint_iff]
    intro S _ T _ hne
    rcases hne with ⟨x, hxS, hxT⟩
    exact box14_disjoint x hxS hxT
  have hmeas : ∀ S ∈ (subs14 : Finset (Finset (Fin 3))),
      MeasurableSet (Box14 S) := by
    intro S _
    exact box14_measurable S
  rw [measureReal_biUnion_finset hpair hmeas, subs14_eq]
  have h1 : ({0, 1} : Finset (Fin 3)) ∉
      ({{0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by decide
  rw [Finset.sum_insert (a := ({0, 1} : Finset (Fin 3)))
    (s := ({{0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3)))) h1]
  have h2 : ({0, 2} : Finset (Fin 3)) ∉
      ({{1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by decide
  rw [Finset.sum_insert (a := ({0, 2} : Finset (Fin 3)))
    (s := ({{1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3)))) h2]
  have h3 : ({1, 2} : Finset (Fin 3)) ∉
      ({{0, 1, 2}} : Finset (Finset (Fin 3))) := by decide
  rw [Finset.sum_insert (a := ({1, 2} : Finset (Fin 3)))
    (s := ({{0, 1, 2}} : Finset (Finset (Fin 3)))) h3]
  rw [Finset.sum_singleton]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  simp [sample3_14_real_box, Fin.prod_univ_three, Finset.mem_insert, Finset.mem_singleton,
    h20, h21, h10]
  norm_num

end

end awesome_exams.ma212.midterm.y2022_fall.p1_4
