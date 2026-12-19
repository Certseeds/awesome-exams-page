module

public import awesome_exams.ma101a.final.y2021_fall.p5.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue


set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2021_fall.p5

open Filter
open scoped Topology

public section

theorem p5 : p5_stmt := by
  intro a b f hab hdiff htop M δ hδ
  by_contra hcon
  have hle : ∀ x ∈ Set.Ioo a (a + δ) ∩ Set.Ioo a b, M ≤ deriv f x := by
    intro x hx
    exact not_lt.mp (fun hlt => hcon ⟨x, hx, hlt⟩)
  set c : ℝ := min (a + δ) b with hcdef
  have hac : a < c := by
    rw [hcdef]
    exact lt_min (by linarith) hab
  set x0 : ℝ := (a + c) / 2 with hx0def
  have hx0a : a < x0 := by
    rw [hx0def]
    linarith
  have hx0c : x0 < c := by
    rw [hx0def]
    linarith
  have hx0b : x0 < b := lt_of_lt_of_le hx0c (min_le_right _ _)
  have hx0δ : x0 < a + δ := lt_of_lt_of_le hx0c (min_le_left _ _)
  set B : ℝ := f x0 + |M| * (x0 - a) with hBdef
  have hbound : ∀ x ∈ Set.Ioo a x0, f x ≤ B := by
    intro x hx
    have hxx0 : x < x0 := hx.2
    have hsub : Set.Icc x x0 ⊆ Set.Ioo a b := by
      intro y hy
      exact ⟨by linarith [hx.1, hy.1], by linarith [hy.2, hx0b]⟩
    have hcont : ContinuousOn f (Set.Icc x x0) := hdiff.continuousOn.mono hsub
    have hfd : DifferentiableOn ℝ f (Set.Ioo x x0) :=
      hdiff.mono (fun y hy => hsub ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
    obtain ⟨c', hc'mem, hc'eq⟩ := exists_deriv_eq_slope f hxx0 hcont hfd
    have hcmem : c' ∈ Set.Ioo a (a + δ) ∩ Set.Ioo a b := by
      refine ⟨⟨by linarith [hc'mem.1, hx.1], by linarith [hc'mem.2, hx0δ]⟩,
        ⟨by linarith [hc'mem.1, hx.1], by linarith [hc'mem.2, hx0b]⟩⟩
    have hlow : M ≤ deriv f c' := hle c' hcmem
    rw [hc'eq] at hlow
    have hpos : 0 < x0 - x := by linarith
    have hmul : M * (x0 - x) ≤ f x0 - f x := (le_div_iff₀ hpos).mp hlow
    have hfx : f x ≤ f x0 - M * (x0 - x) := by linarith
    have h1 : -M * (x0 - x) ≤ |M| * (x0 - x) :=
      mul_le_mul_of_nonneg_right (neg_le_abs M) (le_of_lt hpos)
    have h2 : |M| * (x0 - x) ≤ |M| * (x0 - a) :=
      mul_le_mul_of_nonneg_left (by linarith [hx.1]) (abs_nonneg M)
    rw [hBdef]
    linarith
  have hgt : ∀ᶠ x : ℝ in 𝓝[>] a, B < f x :=
    htop.eventually (Filter.eventually_gt_atTop B)
  have hltx0 : ∀ᶠ x : ℝ in 𝓝[>] a, x < x0 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hx0a)
  have hx0_ev : ∀ᶠ x : ℝ in 𝓝[>] a, x ∈ Set.Ioo a x0 := by
    filter_upwards [self_mem_nhdsWithin, hltx0] with x hxa hlt
    exact ⟨hxa, hlt⟩
  obtain ⟨x, hxgt, hxmem⟩ := (hgt.and hx0_ev).exists
  have := hbound x hxmem
  linarith

end

end awesome_exams.ma101a.final.y2021_fall.p5
