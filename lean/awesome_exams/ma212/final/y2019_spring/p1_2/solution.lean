module

public import awesome_exams.ma212.final.y2019_spring.p1_2.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Order.CompletePartialOrder
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2019_spring.p1_2

open MeasureTheory
open scoped ENNReal

public section

private def unitSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private def diffRegion : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.1 - p.2| < 1 / 2}

private def triangleOne : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ p.1 - p.2 ≥ 1 / 2}

private def triangleTwo : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ p.2 - p.1 ≥ 1 / 2}

private lemma unitSquare_measurable : MeasurableSet unitSquare := by
  unfold unitSquare
  exact measurableSet_Icc.prod measurableSet_Icc

private lemma diffRegion_measurable : MeasurableSet diffRegion := by
  unfold diffRegion
  measurability

private lemma triangleOne_measurable : MeasurableSet triangleOne := by
  unfold triangleOne
  measurability

private lemma triangleTwo_measurable : MeasurableSet triangleTwo := by
  unfold triangleTwo
  measurability

private lemma volume_triangleOne :
    (volume.prod volume).real triangleOne = 1 / 8 := by
  have hTmeas : MeasurableSet triangleOne := triangleOne_measurable
  have hinner : ∀ x : ℝ, volume (Prod.mk x ⁻¹' triangleOne) =
      (Set.Icc (1 / 2 : ℝ) 1).indicator (fun x : ℝ => ENNReal.ofReal (x - 1 / 2)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (1 / 2 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' triangleOne = Set.Icc (0 : ℝ) (x - 1 / 2) := by
        ext y
        unfold triangleOne
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc]
        constructor
        · rintro ⟨hx0, hx1, hy0, hy1, hdiff⟩
          exact ⟨hy0, by linarith⟩
        · intro hy
          have hx0 : 0 ≤ x := by linarith [hx.1]
          have hx1 : x ≤ 1 := hx.2
          have hy0 : 0 ≤ y := hy.1
          have hy1 : y ≤ 1 := by linarith [hy.2, hx.1]
          have hdiff : x - y ≥ 1 / 2 := by linarith [hy.2]
          exact ⟨hx0, hx1, hy0, hy1, hdiff⟩
      rw [hset, Real.volume_Icc]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' triangleOne = ∅ := by
        ext y
        unfold triangleOne
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx0, hx1, hy0, hy1, hdiff⟩
        exact hx ⟨by linarith [hy0, hdiff], hx1⟩
      rw [hset, measure_empty]
  have hprod : volume.prod volume triangleOne = ENNReal.ofReal (1 / 8) := by
    rw [Measure.prod_apply hTmeas]
    rw [lintegral_congr hinner]
    rw [lintegral_indicator measurableSet_Icc]
    have hint : IntegrableOn (fun x : ℝ => x - 1 / 2) (Set.Icc (1 / 2 : ℝ) 1) volume :=
      (by fun_prop : Continuous fun x : ℝ => x - 1 / 2).integrableOn_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (1 / 2 : ℝ) 1)] (fun x : ℝ => x - 1 / 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      simp only [Set.mem_Icc] at hx
      exact sub_nonneg.mpr hx.1
    have hreal : ∫ x in Set.Icc (1 / 2 : ℝ) 1, (x - 1 / 2) = 1 / 8 := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ => x).intervalIntegrable (1 / 2) 1)
        ((by fun_prop : Continuous fun x : ℝ => (1 / 2 : ℝ)).intervalIntegrable (1 / 2) 1)]
      rw [integral_id, intervalIntegral.integral_const]
      norm_num
    calc ∫⁻ x in Set.Icc (1 / 2 : ℝ) 1, ENNReal.ofReal (x - 1 / 2)
        = ENNReal.ofReal (∫ x in Set.Icc (1 / 2 : ℝ) 1, (x - 1 / 2)) := by
          exact (ofReal_integral_eq_lintegral_ofReal
            (μ := volume.restrict (Set.Icc (1 / 2 : ℝ) 1)) hint hnn).symm
      _ = ENNReal.ofReal (1 / 8) := by rw [hreal]
  rw [measureReal_def, hprod, ENNReal.toReal_ofReal (by norm_num)]

private lemma swap_preimage_triangleOne :
    (Prod.swap ⁻¹' triangleOne : Set (ℝ × ℝ)) = triangleTwo := by
  ext p
  unfold triangleOne triangleTwo
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Prod.swap_prod_mk]
  tauto

private lemma volume_triangleTwo :
    (volume.prod volume).real triangleTwo = 1 / 8 := by
  have hTmeas : MeasurableSet triangleOne := triangleOne_measurable
  calc (volume.prod volume).real triangleTwo
      = (volume.prod volume).real (Prod.swap ⁻¹' triangleOne) := by
          rw [swap_preimage_triangleOne]
    _ = (Measure.map Prod.swap (volume.prod volume)).real triangleOne :=
        (map_measureReal_apply measurable_swap hTmeas).symm
    _ = (volume.prod volume).real triangleOne := by
        rw [Measure.prod_swap]
    _ = 1 / 8 := volume_triangleOne

private lemma unitSquare_real :
    (volume.prod volume).real unitSquare = 1 := by
  unfold unitSquare
  rw [measureReal_prod_prod]
  have h1 : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [measureReal_def, Real.volume_Icc]
    norm_num
  rw [h1, mul_one]

private lemma unitSquare_measure_ne_top :
    (volume.prod volume) unitSquare ≠ ∞ := by
  have hreal := unitSquare_real
  rw [measureReal_def] at hreal
  intro htop
  rw [htop, ENNReal.toReal_top] at hreal
  norm_num at hreal

private lemma diff_eq_union :
    unitSquare \ diffRegion = triangleOne ∪ triangleTwo := by
  ext p
  constructor
  · intro hp
    rw [Set.mem_sdiff] at hp
    rcases hp with ⟨hp_sq, hp_not⟩
    simp only [unitSquare, Set.mem_prod, Set.mem_Icc] at hp_sq
    rcases hp_sq with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    simp only [diffRegion, Set.mem_setOf_eq] at hp_not
    by_cases hd : 0 ≤ p.1 - p.2
    · have habs : |p.1 - p.2| = p.1 - p.2 := abs_of_nonneg hd
      have hge : p.1 - p.2 ≥ 1 / 2 := by
        by_contra hlt
        exact hp_not (by rw [habs]; exact lt_of_not_ge hlt)
      apply Or.inl
      simp only [triangleOne, Set.mem_setOf_eq]
      exact ⟨hx0, hx1, hy0, hy1, hge⟩
    · have hdneg : p.1 - p.2 < 0 := lt_of_not_ge hd
      have habs : |p.1 - p.2| = -(p.1 - p.2) := abs_of_neg hdneg
      have hge : p.2 - p.1 ≥ 1 / 2 := by
        by_contra hlt
        exact hp_not (by rw [habs]; linarith)
      apply Or.inr
      simp only [triangleTwo, Set.mem_setOf_eq]
      exact ⟨hx0, hx1, hy0, hy1, hge⟩
  · intro hp
    rcases hp with hp | hp
    · simp only [triangleOne, Set.mem_setOf_eq] at hp
      rcases hp with ⟨hx0, hx1, hy0, hy1, hge⟩
      rw [Set.mem_sdiff]
      constructor
      · simp only [unitSquare, Set.mem_prod, Set.mem_Icc]
        exact ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      · simp only [diffRegion, Set.mem_setOf_eq]
        intro hlt
        have hpos : 0 ≤ p.1 - p.2 := by linarith
        rw [abs_of_nonneg hpos] at hlt
        linarith
    · simp only [triangleTwo, Set.mem_setOf_eq] at hp
      rcases hp with ⟨hx0, hx1, hy0, hy1, hge⟩
      rw [Set.mem_sdiff]
      constructor
      · simp only [unitSquare, Set.mem_prod, Set.mem_Icc]
        exact ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      · simp only [diffRegion, Set.mem_setOf_eq]
        intro hlt
        have hnonpos : p.1 - p.2 ≤ 0 := by linarith
        rw [abs_of_nonpos hnonpos] at hlt
        linarith

private lemma triangles_disjoint : Disjoint triangleOne triangleTwo := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  simp only [triangleOne, triangleTwo, Set.mem_setOf_eq] at hp1 hp2
  linarith [hp1.2.2.2.2, hp2.2.2.2.2]

private lemma unitSquare_diff_real :
    (volume.prod volume).real (unitSquare \ diffRegion) = 1 / 4 := by
  rw [diff_eq_union]
  have hdisj : Disjoint triangleOne triangleTwo := triangles_disjoint
  have hT2meas : MeasurableSet triangleTwo := triangleTwo_measurable
  have h1 : (volume.prod volume) triangleOne ≠ ∞ := by
    intro htop
    have hle : (volume.prod volume) triangleOne ≤ (volume.prod volume) unitSquare := by
      apply measure_mono
      intro p hp
      simp only [triangleOne, unitSquare, Set.mem_setOf_eq, Set.mem_prod,
        Set.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
    rw [htop] at hle
    have htop_sq : (volume.prod volume) unitSquare = ∞ :=
      le_antisymm le_top hle
    exact unitSquare_measure_ne_top htop_sq
  have h2 : (volume.prod volume) triangleTwo ≠ ∞ := by
    intro htop
    have hle : (volume.prod volume) triangleTwo ≤ (volume.prod volume) unitSquare := by
      apply measure_mono
      intro p hp
      simp only [triangleTwo, unitSquare, Set.mem_setOf_eq, Set.mem_prod,
        Set.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
    rw [htop] at hle
    have htop_sq : (volume.prod volume) unitSquare = ∞ :=
      le_antisymm le_top hle
    exact unitSquare_measure_ne_top htop_sq
  rw [measureReal_union (μ := volume.prod volume) hdisj hT2meas h1 h2,
    volume_triangleOne, volume_triangleTwo]
  norm_num

theorem p1_2 : p1_2_stmt := by
  have hDmeas : MeasurableSet diffRegion := diffRegion_measurable
  have hsqmeas : MeasurableSet unitSquare := unitSquare_measurable
  have hsub : unitSquare \ diffRegion ⊆ unitSquare := Set.sdiff_subset
  have hdiffmeas : MeasurableSet (unitSquare \ diffRegion) := hsqmeas.diff hDmeas
  have hsplit : diffRegion ∩ unitSquare = unitSquare \ (unitSquare \ diffRegion) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  calc probDiffGap
      = uniformPair.real diffRegion := by unfold probDiffGap diffRegion; rfl
    _ = ((volume.prod volume).restrict unitSquare).real diffRegion := by
        unfold uniformPair uniformUnit unitSquare
        rw [Measure.prod_restrict]
    _ = (volume.prod volume).real (diffRegion ∩ unitSquare) := by
        rw [measureReal_restrict_apply hDmeas]
    _ = (volume.prod volume).real (unitSquare \ (unitSquare \ diffRegion)) := by rw [hsplit]
    _ = (volume.prod volume).real unitSquare -
        (volume.prod volume).real (unitSquare \ diffRegion) := by
        exact measureReal_sdiff (μ := volume.prod volume) hsub hdiffmeas unitSquare_measure_ne_top
    _ = 1 - 1 / 4 := by rw [unitSquare_real, unitSquare_diff_real]
    _ = 3 / 4 := by norm_num

end

end awesome_exams.ma212.final.y2019_spring.p1_2
