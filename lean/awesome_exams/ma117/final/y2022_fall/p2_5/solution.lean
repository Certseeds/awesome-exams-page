module

public import awesome_exams.ma117.final.y2022_fall.p2_5.statement
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p2_5

open MeasureTheory

public section

private lemma denom_ne_zero_of_mem_uIcc {x : ℝ} (hx : x ∈ Set.uIcc (0 : ℝ) 1) :
    x + 1 ≠ 0 := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  simp only [Set.mem_Icc] at hx
  linarith [hx.1]

private lemma cont_A : ContinuousOn (fun x : ℝ => Real.exp x / (x + 1))
    (Set.uIcc (0 : ℝ) 1) := by
  apply ContinuousOn.div
  · exact Real.continuous_exp.continuousOn
  · exact (continuous_id.add continuous_const).continuousOn
  · intro x hx
    exact denom_ne_zero_of_mem_uIcc hx

private lemma cont_B : ContinuousOn (fun x : ℝ => Real.exp x / (x + 1) ^ 2)
    (Set.uIcc (0 : ℝ) 1) := by
  apply ContinuousOn.div
  · exact Real.continuous_exp.continuousOn
  · exact ((continuous_id.add continuous_const).pow 2).continuousOn
  · intro x hx
    have h := denom_ne_zero_of_mem_uIcc hx
    positivity

private lemma cont_g : ContinuousOn
    (fun x : ℝ => Real.exp x / (x + 1) ^ 2 - Real.exp x / (x + 1))
    (Set.uIcc (0 : ℝ) 1) := by
  exact cont_B.sub cont_A

theorem p2_5 : p2_5_stmt := by
  intro a ha
  unfold I2_5a at ha
  unfold I2_5b
  rw [← ha]
  let F : ℝ → ℝ := fun x => -(Real.exp x / (x + 1))
  let g : ℝ → ℝ := fun x =>
    Real.exp x / (x + 1) ^ 2 - Real.exp x / (x + 1)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (g x) x := by
    intro x hx
    have hx10 : x + 1 ≠ 0 := denom_ne_zero_of_mem_uIcc hx
    have hexp : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have hden : HasDerivAt (fun y : ℝ => y + 1) 1 x :=
      (hasDerivAt_id x).add_const 1
    have hquot : HasDerivAt (fun y : ℝ => Real.exp y / (y + 1))
        ((Real.exp x * (x + 1) - Real.exp x * 1) / (x + 1) ^ 2) x :=
      hexp.div hden hx10
    have hneg := hquot.neg
    have hfield :
        -((Real.exp x * (x + 1) - Real.exp x * 1) / (x + 1) ^ 2) =
          Real.exp x / (x + 1) ^ 2 - Real.exp x / (x + 1) := by
      field_simp [hx10]
      ring
    change HasDerivAt F (g x) x
    rw [show g x = -((Real.exp x * (x + 1) - Real.exp x * 1) / (x + 1) ^ 2) from
      hfield.symm]
    exact hneg
  have hgint : IntervalIntegrable g MeasureTheory.volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable cont_g
  have hBint : IntervalIntegrable (fun x : ℝ => Real.exp x / (x + 1) ^ 2)
      MeasureTheory.volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable cont_B
  have hAint : IntervalIntegrable (fun x : ℝ => Real.exp x / (x + 1))
      MeasureTheory.volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable cont_A
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hgint
  have hsub := intervalIntegral.integral_sub hBint hAint
  have hg_eq : (∫ x in (0 : ℝ)..1, g x) =
      (∫ x in (0 : ℝ)..1, Real.exp x / (x + 1) ^ 2) -
        (∫ x in (0 : ℝ)..1, Real.exp x / (x + 1)) := by
    simpa [g] using hsub
  rw [hFTC] at hg_eq
  have hF1 : F 1 = -(Real.exp 1 / 2) := by norm_num [F]
  have hF0 : F 0 = -1 := by norm_num [F]
  rw [hF1, hF0] at hg_eq
  linarith [hg_eq]

end

end awesome_exams.ma117.final.y2022_fall.p2_5
