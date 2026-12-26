module

public import awesome_exams.ma117.midterm.y2021_fall.p1_2.statement
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p1_2

open Filter Topology

public section

theorem p1_2 : p1_2_stmt := by
  intro f g a b hab hf hg hdiff hgpos hfpos hderiv x hx
  let h : ℝ → ℝ := f / g
  have hcont : ContinuousOn h (Set.Icc a b) := by
    have := hf.div hg (fun y hy => ne_of_gt (hgpos y hy))
    simpa [h] using this
  have hderiv_neg : ∀ y ∈ interior (Set.Icc a b), deriv h y < 0 := by
    intro y hy
    rw [interior_Icc] at hy
    obtain ⟨hfy, hgy⟩ := hdiff y hy
    have hyIcc : y ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hy
    have hgypos : 0 < g y := hgpos y hyIcc
    have hdy : deriv h y = (deriv f y * g y - f y * deriv g y) / g y ^ 2 := by
      have hd : HasDerivAt h
          ((deriv f y * g y - f y * deriv g y) / g y ^ 2) y := by
        have := hfy.hasDerivAt.div hgy.hasDerivAt (ne_of_gt hgypos)
        simpa [h] using this
      exact hd.deriv
    rw [hdy]
    exact div_neg_of_neg_of_pos (hderiv y hy) (by positivity)
  have hanti : StrictAntiOn h (Set.Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc a b) hcont hderiv_neg
  have hxIcc : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx
  have hbIcc : b ∈ Set.Icc a b := ⟨le_of_lt hab, le_rfl⟩
  have hlt : h b < h x := hanti hxIcc hbIcc hx.2
  have hlt' : f b / g b < f x / g x := by
    simpa only [h, Pi.div_apply] using hlt
  have hgx : 0 < g x := hgpos x hxIcc
  have hgb : 0 < g b := hgpos b hbIcc
  have hcross : f b * g x < f x * g b := (div_lt_div_iff₀ hgb hgx).mp hlt'
  linarith

end

end awesome_exams.ma117.midterm.y2021_fall.p1_2
