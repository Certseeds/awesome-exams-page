module

public import awesome_exams.ma117.midterm.y2022_fall.p1_3.statement
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p1_3

open Filter Topology MeasureTheory

public section

theorem p1_3 : p1_3_stmt := by
  change ∫ x in (Real.pi / 6)..(Real.pi / 2),
    (Real.cos x / Real.sin x ^ 2 + Real.cos x) = 3 / 2
  let F : ℝ → ℝ := fun x => -1 / Real.sin x + Real.sin x
  let f' : ℝ → ℝ := fun x => Real.cos x / Real.sin x ^ 2 + Real.cos x
  have hle : Real.pi / 6 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hsin_ne : ∀ x ∈ Set.uIcc (Real.pi / 6) (Real.pi / 2), Real.sin x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    rcases hx with ⟨hx1, hx2⟩
    have hx0 : 0 < x := by linarith [Real.pi_pos]
    have hxpi : x < Real.pi := by linarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi).ne'
  have hderiv : ∀ x ∈ Set.uIcc (Real.pi / 6) (Real.pi / 2), HasDerivAt F (f' x) x := by
    intro x hx
    have hs := hsin_ne x hx
    have hdiv : HasDerivAt (fun x : ℝ => (-1 : ℝ) / Real.sin x)
        (Real.cos x / Real.sin x ^ 2) x := by
      have h := (hasDerivAt_const x (-1 : ℝ)).div (Real.hasDerivAt_sin x) hs
      convert h using 1
      ring
    have h := hdiv.add (Real.hasDerivAt_sin x)
    convert h using 1
  have hcont : ContinuousOn f' (Set.uIcc (Real.pi / 6) (Real.pi / 2)) := by
    have hcos : ContinuousOn (fun x : ℝ => Real.cos x)
        (Set.uIcc (Real.pi / 6) (Real.pi / 2)) := Real.continuous_cos.continuousOn
    have hsin : ContinuousOn (fun x : ℝ => Real.sin x)
        (Set.uIcc (Real.pi / 6) (Real.pi / 2)) := Real.continuous_sin.continuousOn
    have hsin2 : ContinuousOn (fun x : ℝ => Real.sin x ^ 2)
        (Set.uIcc (Real.pi / 6) (Real.pi / 2)) := hsin.pow 2
    have hsin2ne : ∀ x ∈ Set.uIcc (Real.pi / 6) (Real.pi / 2), Real.sin x ^ 2 ≠ 0 := by
      intro x hx
      exact pow_ne_zero 2 (hsin_ne x hx)
    have hq : ContinuousOn (fun x : ℝ => Real.cos x / Real.sin x ^ 2)
        (Set.uIcc (Real.pi / 6) (Real.pi / 2)) := hcos.div hsin2 hsin2ne
    exact hq.add hcos
  have hint : IntervalIntegrable f' volume (Real.pi / 6) (Real.pi / 2) :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.sin_pi_div_two, Real.sin_pi_div_six]
  norm_num

end

end awesome_exams.ma117.midterm.y2022_fall.p1_3
