module

public import awesome_exams.ma117.final.y2019_fall.p1_3.statement
import Mathlib.Analysis.Convex.Deriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p1_3

open Filter
open scoped Topology

public section

theorem p1_3 : p1_3_stmt := by
  intro a b c f hac hcb hdiff hconv
  constructor
  · intro hmin
    exact hmin.deriv_eq_zero
  · intro hderiv
    have hc_mem : c ∈ Set.Ioo a b := ⟨hac, hcb⟩
    have hdiffc : DifferentiableAt ℝ f c :=
      hdiff.differentiableAt (Ioo_mem_nhds hac hcb)
    have hnonneg : ∀ x ∈ Set.Ioo a b, f c ≤ f x := by
      intro x hx
      rcases lt_trichotomy x c with hxc | rfl | hcx
      · have hs : slope f x c ≤ 0 := by
          have h := hconv.slope_le_deriv hx hc_mem hxc hdiffc
          simpa [hderiv] using h
        rw [slope_def_field] at hs
        have hpos : 0 < c - x := sub_pos.mpr hxc
        have hmul : (f c - f x) / (c - x) * (c - x) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hs hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at hmul
        linarith
      · exact le_rfl
      · have hs : 0 ≤ slope f c x := by
          have h := hconv.deriv_le_slope hc_mem hx hcx hdiffc
          simpa [hderiv] using h
        rw [slope_def_field] at hs
        have hpos : 0 < x - c := sub_pos.mpr hcx
        have hmul : 0 ≤ (f x - f c) / (x - c) * (x - c) :=
          mul_nonneg hs hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at hmul
        linarith
    change ∀ᶠ x in 𝓝 c, f c ≤ f x
    exact eventually_of_mem (Ioo_mem_nhds hac hcb) hnonneg

end

end awesome_exams.ma117.final.y2019_fall.p1_3
