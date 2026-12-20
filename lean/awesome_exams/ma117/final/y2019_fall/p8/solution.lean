module

public import awesome_exams.ma117.final.y2019_fall.p8.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p8

open MeasureTheory Filter
open scoped Topology

public section

theorem p8 : p8_stmt := by
  let φ : ℝ → ℝ := fun t => t / (1 + t ^ 4)
  have hφ_cont : Continuous φ := by
    dsimp [φ]
    refine continuous_id.div (continuous_const.add (continuous_id.pow 4)) ?_
    intro t
    have ht4 : 0 ≤ t ^ 4 := by positivity
    linarith
  have hinner : HasDerivAt (fun u : ℝ => ∫ t in (2 : ℝ)..u, φ t) (φ 2) 2 := by
    have hint : IntervalIntegrable φ volume (2 : ℝ) 2 :=
      hφ_cont.continuousOn.intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter φ (𝓝 2) :=
      hφ_cont.stronglyMeasurableAtFilter volume (𝓝 2)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hφ_cont.continuousAt
  have hq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) 2 2 := by
    have h := (hasDerivAt_pow 2 (2 : ℝ)).div_const 2
    convert h using 1; norm_num
  have hcomp0 := hinner.comp_of_eq (2 : ℝ) hq (by norm_num)
  have hcomp : HasDerivAt g8 (φ 2 * 2) 2 := by
    convert hcomp0 using 1
    funext x
    simp [g8, φ]
  have hg2 : g8 2 = 0 := by
    have h2 : (2 : ℝ) ^ 2 / 2 = 2 := by norm_num
    simp only [g8, h2]
    simp
  have hf : HasDerivAt f8 (Real.exp (g8 2) * (φ 2 * 2)) 2 := by
    have h := (Real.hasDerivAt_exp (g8 2)).comp 2 hcomp
    convert h using 1
    funext x
    simp [f8]
  have hfval : HasDerivAt f8 (4 / 17) 2 := by
    convert hf using 1
    rw [hg2]
    simp [φ]
    norm_num
  exact hfval.deriv

end

end awesome_exams.ma117.final.y2019_fall.p8
