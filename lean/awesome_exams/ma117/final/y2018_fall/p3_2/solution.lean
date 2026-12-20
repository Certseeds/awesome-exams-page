module

public import awesome_exams.ma117.final.y2018_fall.p3_2.statement
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p3_2

open MeasureTheory
open scoped Interval

public section

theorem p3_2 : p3_2_stmt := by
  intro a b f hab hcont hpos
  let F : ℝ → ℝ := fun x => (∫ t in a..x, f t) + (∫ t in b..x, f t)
  have hUIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have hintIcc : IntegrableOn f (Set.Icc a b) volume := hcont.integrableOn_Icc
  have hint_uIcc : IntegrableOn f (Set.uIcc a b) volume := by
    simpa [hUIcc] using hintIcc
  have hint_ab : IntervalIntegrable f volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab.le hcont
  have hb_mem_uIcc : b ∈ Set.uIcc a b := by
    rw [hUIcc]
    exact ⟨hab.le, le_rfl⟩
  have hprim1 : ContinuousOn (fun x : ℝ => ∫ t in a..x, f t) (Set.Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := f)
      (a := a) (b := b) hint_uIcc
    simpa [hUIcc] using h
  have hprim2 : ContinuousOn (fun x : ℝ => ∫ t in b..x, f t) (Set.Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (f := f)
      (a := b) (b₁ := a) (b₂ := b) hint_ab hb_mem_uIcc
    simpa [hUIcc] using h
  have hF_cont : ContinuousOn F (Set.Icc a b) := hprim1.add hprim2
  have hF_eq : ∀ x ∈ Set.Icc a b,
      F x = 2 * (∫ t in a..x, f t) - ∫ t in a..b, f t := by
    intro x hx
    have hcont_ax : ContinuousOn f (Set.Icc a x) :=
      hcont.mono (Set.Icc_subset_Icc le_rfl hx.2)
    have hcont_xb : ContinuousOn f (Set.Icc x b) :=
      hcont.mono (Set.Icc_subset_Icc hx.1 le_rfl)
    have hint_ax : IntervalIntegrable f volume a x :=
      ContinuousOn.intervalIntegrable_of_Icc hx.1 hcont_ax
    have hint_xb : IntervalIntegrable f volume x b :=
      ContinuousOn.intervalIntegrable_of_Icc hx.2 hcont_xb
    have hadd : (∫ t in a..b, f t) = (∫ t in a..x, f t) + (∫ t in x..b, f t) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_ax hint_xb).symm
    have hbx : (∫ t in b..x, f t) = (∫ t in a..x, f t) - (∫ t in a..b, f t) := by
      rw [intervalIntegral.integral_symm (f := f) (a := x) (b := b)]
      linarith [hadd]
    dsimp [F]
    rw [hbx]
    ring
  have hIpos : 0 < ∫ t in a..b, f t := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hint_ab
    · intro x hx
      exact hpos x (Set.Ioo_subset_Icc_self hx)
    · exact hab
  have hFa : F a = -∫ t in a..b, f t := by
    dsimp [F]
    simp [intervalIntegral.integral_same,
      intervalIntegral.integral_symm (f := f) (a := a) (b := b)]
  have hFb : F b = ∫ t in a..b, f t := by
    dsimp [F]
    simp [intervalIntegral.integral_same]
  have hFa_neg : F a < 0 := by
    rw [hFa]
    linarith
  have hFb_pos : 0 < F b := by
    rw [hFb]
    exact hIpos
  have hmem : (0 : ℝ) ∈ Set.Icc (F a) (F b) :=
    ⟨le_of_lt hFa_neg, le_of_lt hFb_pos⟩
  obtain ⟨x, hxIcc, hFx⟩ := intermediate_value_Icc hab.le hF_cont hmem
  have hxa : a < x := by
    refine lt_of_le_of_ne hxIcc.1 ?_
    intro h
    rw [← h] at hFx
    linarith [hFa_neg]
  have hxb : x < b := by
    refine lt_of_le_of_ne hxIcc.2 ?_
    intro h
    rw [h] at hFx
    linarith [hFb_pos]
  have hstrict : StrictMonoOn F (Set.Icc a b) := by
    intro x hx y hy hxy
    have hcont_xy : ContinuousOn f (Set.Icc x y) :=
      hcont.mono (Set.Icc_subset_Icc hx.1 hy.2)
    have hint_xy : IntervalIntegrable f volume x y :=
      ContinuousOn.intervalIntegrable_of_Icc hxy.le hcont_xy
    have hIntpos : 0 < ∫ t in x..y, f t := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on hint_xy
      · intro t ht
        exact hpos t (Set.Icc_subset_Icc hx.1 hy.2 (Set.Ioo_subset_Icc_self ht))
      · exact hxy
    have hcont_ax : ContinuousOn f (Set.Icc a x) :=
      hcont.mono (Set.Icc_subset_Icc le_rfl hx.2)
    have hint_ax : IntervalIntegrable f volume a x :=
      ContinuousOn.intervalIntegrable_of_Icc hx.1 hcont_ax
    have hadd : (∫ t in a..y, f t) = (∫ t in a..x, f t) + (∫ t in x..y, f t) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_ax hint_xy).symm
    have hdiff : F y - F x = 2 * ∫ t in x..y, f t := by
      rw [hF_eq y hy, hF_eq x hx]
      linarith [hadd]
    linarith
  have hFx' : (∫ t in a..x, f t) + (∫ t in b..x, f t) = 0 := by
    simpa [F] using hFx
  refine ⟨x, ⟨⟨hxa, hxb⟩, hFx'⟩, ?_⟩
  intro y hy
  obtain ⟨hyIoo, hy0⟩ := hy
  have hyF : F y = 0 := by
    dsimp [F]
    exact hy0
  have hxIcc' : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ⟨hxa, hxb⟩
  have hyIcc : y ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hyIoo
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hstrict hyIcc hxIcc' hlt
    rw [hyF, hFx] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hstrict hxIcc' hyIcc hgt
    rw [hyF, hFx] at h
    exact absurd h (lt_irrefl 0)

end

end awesome_exams.ma117.final.y2018_fall.p3_2
