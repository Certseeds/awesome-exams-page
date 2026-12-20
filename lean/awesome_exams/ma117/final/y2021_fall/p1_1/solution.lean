module

public import awesome_exams.ma117.final.y2021_fall.p1_1.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p1_1

open MeasureTheory

public section

theorem p1_1 : p1_1_stmt := by
  intro a f ha hcont
  have h_le0 : -a ≤ 0 := by linarith
  have h_le1 : (0 : ℝ) ≤ a := by linarith
  have hcont_neg0 : ContinuousOn f (Set.uIcc (-a) 0) := by
    apply hcont.mono
    rw [Set.uIcc_of_le h_le0]
    intro x hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hcont_0a : ContinuousOn f (Set.uIcc 0 a) := by
    apply hcont.mono
    rw [Set.uIcc_of_le h_le1]
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  have hint_neg0 : IntervalIntegrable f volume (-a) 0 := hcont_neg0.intervalIntegrable
  have hint_0a : IntervalIntegrable f volume 0 a := hcont_0a.intervalIntegrable
  have hneg_cont : ContinuousOn (fun x : ℝ => f (-x)) (Set.uIcc (0 : ℝ) a) := by
    have hmap : Set.MapsTo (fun x : ℝ => -x) (Set.uIcc (0 : ℝ) a) (Set.Icc (-a) a) := by
      intro x hx
      rw [Set.uIcc_of_le h_le1] at hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact hcont.comp continuous_neg.continuousOn hmap
  have hint_neg : IntervalIntegrable (fun x : ℝ => f (-x)) volume 0 a :=
    hneg_cont.intervalIntegrable
  have h1 : (∫ x in (-a)..(0 : ℝ), f x) = ∫ x in (0 : ℝ)..a, f (-x) := by
    simp [intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := a)]
  have h2 : (∫ x in (-a)..(0 : ℝ), f x) + (∫ x in (0 : ℝ)..a, f x) =
      ∫ x in (-a)..a, f x :=
    intervalIntegral.integral_add_adjacent_intervals hint_neg0 hint_0a
  rw [← h2, h1]
  rw [← intervalIntegral.integral_add hint_neg hint_0a]
  apply intervalIntegral.integral_congr
  intro x _
  ring

end

end awesome_exams.ma117.final.y2021_fall.p1_1
