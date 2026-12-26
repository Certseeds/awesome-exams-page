module

public import awesome_exams.ma212.midterm.y2023_fall.p3_1.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_1

open MeasureTheory

@[expose] public section

private lemma p31_abstract {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A B : Set Ω) (_hA : MeasurableSet A) (hB : MeasurableSet B)
    (hPA : P.real A = 2 / 5) (hPB : P.real B = 7 / 10) :
    (¬ Disjoint A B ∧ 1 / 10 ≤ P.real (A ∩ B)) ∧
    (A ∪ B = Set.univ →
      P.real (A ∩ B) = 1 / 10 ∧ ¬ (P.real (A ∩ B) = P.real A * P.real B)) := by
  have hunion_sum := measureReal_union_add_inter (μ := P) (s := A) (t := B) hB
  have hunion_le : P.real (A ∪ B) ≤ 1 := by
    have h := measureReal_mono (μ := P) (Set.subset_univ (A ∪ B))
    rw [probReal_univ] at h
    exact h
  have hinter_ge : 1 / 10 ≤ P.real (A ∩ B) := by linarith
  have hnotdisj : ¬ Disjoint A B := by
    intro hd
    have hzero : P.real (A ∩ B) = 0 := by
      rw [Set.disjoint_iff_inter_eq_empty.mp hd, measureReal_empty]
    linarith
  refine ⟨⟨hnotdisj, hinter_ge⟩, ?_⟩
  intro hU
  have hUnion_one : P.real (A ∪ B) = 1 := by
    rw [hU, probReal_univ]
  have hinter : P.real (A ∩ B) = 1 / 10 := by linarith
  have hne : P.real (A ∩ B) ≠ P.real A * P.real B := by
    rw [hinter, hPA, hPB]
    norm_num
  exact ⟨hinter, hne⟩

private lemma unitMeasure31_real_Icc (c d : ℝ) (hc : 0 ≤ c) (hd : d ≤ 1) :
    unitMeasure31.real (Set.Icc c d) = max (d - c) 0 := by
  unfold unitMeasure31
  rw [measureReal_restrict_apply measurableSet_Icc]
  have hsub : Set.Icc c d ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨le_trans hc hx.1, le_trans hx.2 hd⟩
  rw [Set.inter_eq_left.mpr hsub, Real.volume_real_Icc]

theorem p3_1_1 : p3_1_1_stmt := by
  intro Ω _ P _ A B hA hB hPA hPB
  exact (p31_abstract P A B hA hB hPA hPB).1

theorem p3_1_2 : p3_1_2_stmt := by
  intro Ω _ P _ A B hA hB hPA hPB
  exact (p31_abstract P A B hA hB hPA hPB).2

theorem p3_1_3 : p3_1_3_stmt := by
  have hprob : IsProbabilityMeasure unitMeasure31 := by
    constructor
    unfold unitMeasure31
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  haveI : IsProbabilityMeasure unitMeasure31 := hprob
  have hA_val : unitMeasure31.real intervalA31 = 2 / 5 := by
    unfold intervalA31
    rw [unitMeasure31_real_Icc 0 (2 / 5) le_rfl (by norm_num)]
    norm_num
  refine ⟨hprob, ?_, ?_, ?_⟩
  · intro a b h0a hab hb1 hind
    have hAval := hA_val
    have hBval : unitMeasure31.real (intervalB31 a b) = b - a := by
      unfold intervalB31
      rw [unitMeasure31_real_Icc a b h0a hb1, max_eq_left (sub_nonneg.mpr (le_of_lt hab))]
    have ha_lt : a < 2 / 5 := by
      by_contra hnot
      have hge : 2 / 5 ≤ a := le_of_not_gt hnot
      have hb_gt : 2 / 5 < b := by
        by_contra hnot2
        have hble : b ≤ 2 / 5 := le_of_not_gt hnot2
        have hsubset : intervalB31 a b ⊆ intervalA31 := by
          unfold intervalA31 intervalB31
          intro x hx
          exact ⟨le_trans h0a hx.1, le_trans hx.2 hble⟩
        have hinter_eq : intervalA31 ∩ intervalB31 a b = intervalB31 a b :=
          Set.inter_eq_right.mpr hsubset
        unfold indepGeom31 at hind
        rw [hinter_eq, hAval, hBval] at hind
        nlinarith [hab]
      have hinter_eq : intervalA31 ∩ intervalB31 a b = Set.Icc a (2 / 5) := by
        unfold intervalA31 intervalB31
        rw [Set.Icc_inter_Icc]
        have hmax : (0 : ℝ) ⊔ a = a := max_eq_right h0a
        have hmin : (2 / 5 : ℝ) ⊓ b = 2 / 5 := min_eq_left (le_of_lt hb_gt)
        rw [hmax, hmin]
      have hinter_val : unitMeasure31.real (intervalA31 ∩ intervalB31 a b) = 0 := by
        rw [hinter_eq, unitMeasure31_real_Icc a (2 / 5) h0a (by norm_num)]
        rw [max_eq_right (by linarith : 2 / 5 - a ≤ 0)]
      have hBpos : 0 < unitMeasure31.real (intervalB31 a b) := by
        rw [hBval]; linarith
      unfold indepGeom31 at hind
      rw [hinter_val, hAval, hBval] at hind
      nlinarith [hBpos, hind]
    have hb_gt : 2 / 5 < b := by
      by_contra hnot2
      have hble : b ≤ 2 / 5 := le_of_not_gt hnot2
      have hsubset : intervalB31 a b ⊆ intervalA31 := by
        unfold intervalA31 intervalB31
        intro x hx
        exact ⟨le_trans h0a hx.1, le_trans hx.2 hble⟩
      have hinter_eq : intervalA31 ∩ intervalB31 a b = intervalB31 a b :=
        Set.inter_eq_right.mpr hsubset
      unfold indepGeom31 at hind
      rw [hinter_eq, hAval, hBval] at hind
      nlinarith [hab]
    have hinter_eq : intervalA31 ∩ intervalB31 a b = Set.Icc a (2 / 5) := by
      unfold intervalA31 intervalB31
      rw [Set.Icc_inter_Icc]
      have hmax : (0 : ℝ) ⊔ a = a := max_eq_right h0a
      have hmin : (2 / 5 : ℝ) ⊓ b = 2 / 5 := min_eq_left (le_of_lt hb_gt)
      rw [hmax, hmin]
    have hinter_val : unitMeasure31.real (intervalA31 ∩ intervalB31 a b) = 2 / 5 - a := by
      rw [hinter_eq, unitMeasure31_real_Icc a (2 / 5) h0a (by norm_num)]
      rw [max_eq_left (sub_nonneg.mpr (by linarith))]
    unfold indepGeom31 at hind
    rw [hinter_val, hAval, hBval] at hind
    constructor
    · exact ha_lt
    · linarith
  · intro a h0a ha_lt
    unfold indepGeom31
    have hb_gt : a < 1 - 3 * a / 2 := by nlinarith
    have hb1 : 1 - 3 * a / 2 ≤ 1 := by nlinarith
    have hb2 : (2 / 5 : ℝ) < 1 - 3 * a / 2 := by nlinarith
    have hBval : unitMeasure31.real (intervalB31 a (1 - 3 * a / 2)) =
        (1 - 3 * a / 2) - a := by
      unfold intervalB31
      rw [unitMeasure31_real_Icc a (1 - 3 * a / 2) h0a hb1,
        max_eq_left (sub_nonneg.mpr (le_of_lt hb_gt))]
    have hinter_eq : intervalA31 ∩ intervalB31 a (1 - 3 * a / 2) = Set.Icc a (2 / 5) := by
      unfold intervalA31 intervalB31
      rw [Set.Icc_inter_Icc]
      have hmax : (0 : ℝ) ⊔ a = a := max_eq_right h0a
      have hmin : (2 / 5 : ℝ) ⊓ (1 - 3 * a / 2) = 2 / 5 := min_eq_left (le_of_lt hb2)
      rw [hmax, hmin]
    have hinter_val : unitMeasure31.real
        (intervalA31 ∩ intervalB31 a (1 - 3 * a / 2)) = 2 / 5 - a := by
      rw [hinter_eq, unitMeasure31_real_Icc a (2 / 5) h0a (by norm_num)]
      rw [max_eq_left (sub_nonneg.mpr (by linarith))]
    rw [hinter_val, hA_val, hBval]
    ring
  · intro a h0a ha1
    unfold indepGeom31
    have hBval : unitMeasure31.real (intervalB31 a a) = 0 := by
      unfold intervalB31
      rw [unitMeasure31_real_Icc a a h0a ha1]
      rw [max_eq_right (by linarith : a - a ≤ 0)]
    have hinter_le : unitMeasure31.real (intervalA31 ∩ intervalB31 a a) ≤
        unitMeasure31.real (intervalB31 a a) :=
      measureReal_mono (μ := unitMeasure31) Set.inter_subset_right
    have hinter_zero : unitMeasure31.real (intervalA31 ∩ intervalB31 a a) = 0 := by
      have hnn : 0 ≤ unitMeasure31.real (intervalA31 ∩ intervalB31 a a) := measureReal_nonneg
      linarith
    rw [hinter_zero, hA_val, hBval]
    ring

theorem p3_1 : p3_1_stmt := by
  constructor
  · intro Ω _ P _ A B hA hB hPA hPB
    exact p31_abstract P A B hA hB hPA hPB
  · exact p3_1_3

end

end awesome_exams.ma212.midterm.y2023_fall.p3_1
