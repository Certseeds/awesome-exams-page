module

public import awesome_exams.ma117.midterm.y2020_fall.p2_2.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2020_fall.p2_2

open MeasureTheory

public section

theorem p2_2 : p2_2_stmt := by
  intro f hf hpre
  let F : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, f t
  have hF : ∀ u : ℝ, HasDerivAt F (f u) u := by
    intro u
    exact intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable 0 u)
      (hf.stronglyMeasurableAtFilter volume (nhds u))
      hf.continuousAt
  let q : ℝ → ℝ := fun x => x ^ 3 - 1
  have hq2 : HasDerivAt q (3 * 2 ^ 2) 2 := by
    simpa [q] using (hasDerivAt_pow 3 (2 : ℝ)).sub_const (1 : ℝ)
  have hcomp : HasDerivAt (F ∘ q) (f (q 2) * (3 * 2 ^ 2)) 2 := by
    exact (hF (q 2)).comp 2 hq2
  have h_eq : (fun x : ℝ => x - 1) =ᶠ[nhds (2 : ℝ)] (F ∘ q) := by
    have hmem : Set.Ioi (1 : ℝ) ∈ nhds (2 : ℝ) :=
      isOpen_Ioi.mem_nhds (by norm_num)
    have hev : ∀ᶠ x in nhds (2 : ℝ), 1 ≤ x := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (2 : ℝ) ∈ Set.Ioi (1 : ℝ) by norm_num)] with x hx
      exact le_of_lt hx
    filter_upwards [hev] with x hx
    simpa [F, q] using (hpre x hx).symm
  have hR : HasDerivAt (fun x : ℝ => x - 1) 1 2 := by
    simpa using (hasDerivAt_id' (2 : ℝ)).sub_const (1 : ℝ)
  have hleft : HasDerivAt (F ∘ q) 1 2 :=
    hR.congr_of_eventuallyEq h_eq.symm
  have huniq : f (q 2) * (3 * 2 ^ 2) = 1 := hcomp.unique hleft
  have h12 : f 7 * 12 = 1 := by
    norm_num [q] at huniq ⊢
    exact huniq
  calc
    f 7 = (f 7 * 12) / 12 := by ring
    _ = 1 / 12 := by rw [h12]

end

end awesome_exams.ma117.midterm.y2020_fall.p2_2
