module

public import awesome_exams.ma117.midterm.y2020_fall.p6.statement
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


set_option linter.style.header false
set_option linter.dupNamespace false

open MeasureTheory Filter Topology
namespace awesome_exams.ma117.midterm.y2020_fall.p6

public section

theorem p6_1 : p6_1_stmt := by
  unfold p6_1_stmt
  intro x hx
  have hcont : Continuous (fun t : ℝ => Real.sqrt (t ^ 2 - 1)) := by fun_prop
  have hint : IntervalIntegrable (fun t : ℝ => Real.sqrt (t ^ 2 - 1)) volume (1 : ℝ)
      (1 + 2 * x) :=
    hcont.intervalIntegrable _ _
  have hG : HasDerivAt (fun u : ℝ => ∫ t in (1 : ℝ)..u, Real.sqrt (t ^ 2 - 1))
      (Real.sqrt ((1 + 2 * x) ^ 2 - 1)) (1 + 2 * x) := by
    refine intervalIntegral.integral_hasDerivAt_right hint ?_ ?_
    · exact hcont.stronglyMeasurableAtFilter volume (𝓝 (1 + 2 * x))
    · exact hcont.continuousAt
  have hlin : HasDerivAt (fun y : ℝ => 1 + 2 * y) 2 x := by
    have h := ((hasDerivAt_id' (x := x)).const_mul 2).const_add 1
    simpa using h
  have hcomp := hG.comp (h := fun y : ℝ => 1 + 2 * y) x hlin
  convert hcomp using 1
  · funext y
    rfl
  · ring

theorem p6_2 : p6_2_stmt := by
  unfold p6_2_stmt
  intro y y' hy5 hy hrel
  let g : ℝ → ℝ := fun x => x ^ 2 - (y x) ^ 2 - 9
  have hmem : Set.Ioo (4 : ℝ) 6 ∈ nhds (5 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hg_ev : g =ᶠ[nhds (5 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [hmem] with x hx
    dsimp [g]
    have hxrel := hrel x hx
    linarith
  have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 5 :=
    hasDerivAt_const 5 0
  have hg_zero : HasDerivAt g 0 5 :=
    hconst.congr_of_eventuallyEq hg_ev
  have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * 5) 5 := by
    simpa using hasDerivAt_pow 2 (5 : ℝ)
  have hy2 : HasDerivAt (fun x : ℝ => (y x) ^ 2) (2 * (y 5) * y') 5 := by
    have hpow : HasDerivAt (fun z : ℝ => z ^ 2) (2 * (y 5)) (y 5) := by
      simpa using hasDerivAt_pow 2 (y 5)
    have hcomp := hpow.comp 5 hy
    simpa [Function.comp_def, mul_assoc] using hcomp
  have hsub : HasDerivAt (fun x : ℝ => x ^ 2 - (y x) ^ 2)
      (2 * 5 - 2 * (y 5) * y') 5 := hx2.sub hy2
  have hg_deriv : HasDerivAt g (2 * 5 - 2 * (y 5) * y' - 0) 5 := by
    simpa [g] using hsub.sub_const 9
  have huniq := hg_zero.unique hg_deriv
  have hy' : y' = -5 / 4 := by
    rw [hy5] at huniq
    linarith
  exact ⟨hy', by norm_num⟩

end

end awesome_exams.ma117.midterm.y2020_fall.p6
