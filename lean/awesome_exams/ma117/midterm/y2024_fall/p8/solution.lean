module

public import awesome_exams.ma117.midterm.y2024_fall.p8.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p8

public section

theorem p8 : p8_stmt := by
  intro f hcont hdiff hf0 hmono a ha b hb hab
  have ha0 : (0 : ℝ) < a := ha
  have hb0 : (0 : ℝ) < b := hb
  -- Mean value theorem on `[0, a]`
  have hcont0a : ContinuousOn f (Set.Icc (0 : ℝ) a) :=
    hcont.mono (fun y hy => hy.1)
  have hdiff0a : ∀ x ∈ Set.Ioo (0 : ℝ) a, HasDerivAt f (deriv f x) x := by
    intro x hx
    have hxpos : x ∈ Set.Ioi (0 : ℝ) := hx.1
    exact (hdiff x hxpos).hasDerivAt
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f (deriv f) ha0 hcont0a hdiff0a
  have hca : deriv f c = f a / a := by
    simpa [hf0] using hceq
  -- Mean value theorem on `[a, b]`
  have hcontab : ContinuousOn f (Set.Icc a b) :=
    hcont.mono (fun y hy => le_trans (le_of_lt ha0) hy.1)
  have hdiffab : ∀ x ∈ Set.Ioo a b, HasDerivAt f (deriv f x) x := by
    intro x hx
    have hxpos : x ∈ Set.Ioi (0 : ℝ) := by
      change (0 : ℝ) < x
      linarith [hx.1]
    exact (hdiff x hxpos).hasDerivAt
  obtain ⟨d, hd, hdeq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab hcontab hdiffab
  have hlt : deriv f c < deriv f d :=
    hmono (a := c) (b := d)
      (show c ∈ Set.Ioi (0 : ℝ) from by
        change (0 : ℝ) < c
        linarith [hc.1])
      (show d ∈ Set.Ioi (0 : ℝ) from by
        change (0 : ℝ) < d
        linarith [hd.1])
      (by linarith [hc.2, hd.1])
  have hfa : f a = a * deriv f c := by
    rw [hca]
    field_simp [ha0.ne']
  have hfb : f b - f a = (b - a) * deriv f d := by
    rw [hdeq]
    field_simp [sub_ne_zero.mpr hab.ne']
  have hnum_eq : a * f b - b * f a = a * (b - a) * (deriv f d - deriv f c) := by
    have hfb' : f b = f a + (b - a) * deriv f d := by linarith [hfb]
    rw [hfb', hfa]
    ring
  have hnum_pos : 0 < a * f b - b * f a := by
    rw [hnum_eq]
    exact mul_pos (mul_pos ha0 (sub_pos.mpr hab)) (sub_pos.mpr hlt)
  have hsub_pos : 0 < f b / b - f a / a := by
    have heq : (a * f b - b * f a) / (a * b) = f b / b - f a / a := by
      field_simp [ha0.ne', hb0.ne']
    rw [← heq]
    exact div_pos hnum_pos (mul_pos ha0 hb0)
  linarith [hsub_pos]

end

end awesome_exams.ma117.midterm.y2024_fall.p8
