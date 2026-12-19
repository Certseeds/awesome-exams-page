module

public import awesome_exams.ma101a.final.y2021_fall.p6.statement


set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2021_fall.p6

open MeasureTheory
open scoped intervalIntegral

public section

theorem p6 : p6_stmt := by
  intro f hcont hconv
  rcases hconv with ⟨_, hconv_le⟩
  have hmono : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      f (1 / 2) ≤ (1 / 2) * f x + (1 / 2) * f (1 - x) := by
    intro x hx
    have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := hconv_le hx hx' (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have h' : f ((1 / 2) * x + (1 / 2) * (1 - x)) ≤
        (1 / 2) * f x + (1 / 2) * f (1 - x) := by
      simpa [smul_eq_mul] using h
    have hhalf : (1 / 2) * x + (1 / 2) * (1 - x) = 1 / 2 := by ring
    rwa [hhalf] at h'
  have hinner : ContinuousOn (fun x : ℝ => 1 - x) (Set.Icc (0 : ℝ) 1) := by fun_prop
  have hcomp : ContinuousOn (fun x : ℝ => f (1 - x)) (Set.Icc (0 : ℝ) 1) := by
    convert hcont.comp hinner (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩) using 1
    ext x
    rfl
  have hg_cont : ContinuousOn (fun x : ℝ => (1 / 2) * f x + (1 / 2) * f (1 - x))
      (Set.Icc (0 : ℝ) 1) :=
    (hcont.const_mul (1 / 2 : ℝ)).add (hcomp.const_mul (1 / 2 : ℝ))
  have hint_f : IntervalIntegrable f volume (0 : ℝ) 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hint_comp : IntervalIntegrable (fun x : ℝ => f (1 - x)) volume (0 : ℝ) 1 :=
    hcomp.intervalIntegrable_of_Icc zero_le_one
  have hint_g : IntervalIntegrable
      (fun x : ℝ => (1 / 2) * f x + (1 / 2) * f (1 - x)) volume (0 : ℝ) 1 :=
    hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hle := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
    (intervalIntegrable_const (c := f (1 / 2)) : IntervalIntegrable
      (fun _ : ℝ => f (1 / 2)) volume (0 : ℝ) 1) hint_g hmono
  have hleft : ∫ x in (0 : ℝ)..1, f (1 / 2) = f (1 / 2) := by
    simp
  have hright : ∫ x in (0 : ℝ)..1, ((1 / 2) * f x + (1 / 2) * f (1 - x)) =
      ∫ x in (0 : ℝ)..1, f x := by
    have hint1 : IntervalIntegrable (fun x : ℝ => (1 / 2) * f x) volume (0 : ℝ) 1 :=
      hint_f.const_mul (1 / 2 : ℝ)
    have hint2 : IntervalIntegrable (fun x : ℝ => (1 / 2) * f (1 - x)) volume (0 : ℝ) 1 :=
      hint_comp.const_mul (1 / 2 : ℝ)
    rw [intervalIntegral.integral_add hint1 hint2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hsub : ∫ x in (0 : ℝ)..1, f (1 - x) = ∫ x in (0 : ℝ)..1, f x := by
      have h := intervalIntegral.integral_comp_sub_left (f := f) (a := (0 : ℝ)) (b := 1) 1
      rwa [sub_self, sub_zero] at h
    rw [hsub]
    ring
  rw [hleft, hright] at hle
  exact hle

end

end awesome_exams.ma101a.final.y2021_fall.p6
