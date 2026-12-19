module

public import awesome_exams.ma101a.final.y2023_fall.p6.statement
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2023_fall.p6

open Filter Set
open scoped Topology Interval

public section

/-! # 第 6 题解答：不可导性迫使交点与导数不同 -/

private lemma max_sub_sub_eq (a b c : ℝ) : max a b - c = max (a - c) (b - c) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (sub_le_sub_right hab c)]
  · rw [max_eq_left hba, max_eq_left (sub_le_sub_right hba c)]

private lemma max_div_pos (a b t : ℝ) (ht : 0 < t) :
    max a b / t = max (a / t) (b / t) := by
  rcases le_total a b with hab | hba
  · have hdiv : a / t ≤ b / t := div_le_div_of_nonneg_right hab ht.le
    rw [max_eq_right hab, max_eq_right hdiv]
  · have hdiv : b / t ≤ a / t := div_le_div_of_nonneg_right hba ht.le
    rw [max_eq_left hba, max_eq_left hdiv]

private lemma max_div_neg (a b t : ℝ) (ht : t < 0) :
    max a b / t = min (a / t) (b / t) := by
  rcases le_total a b with hab | hba
  · have hdiv : b / t ≤ a / t := div_le_div_of_nonpos_of_le ht.le hab
    rw [max_eq_right hab, min_eq_right hdiv]
  · have hdiv : a / t ≤ b / t := div_le_div_of_nonpos_of_le ht.le hba
    rw [max_eq_left hba, min_eq_left hdiv]

lemma p6_proof :
    ∀ (f g : ℝ → ℝ) (x0 Lf Lg : ℝ),
      HasDerivAt f Lf x0 → HasDerivAt g Lg x0 →
      ¬ DifferentiableAt ℝ (fun x : ℝ => max (f x) (g x)) x0 →
      f x0 = g x0 ∧ Lf ≠ Lg := by
  intro f g x0 Lf Lg hf hg hnot
  let H : ℝ → ℝ := fun x => max (f x) (g x)
  have hEq : f x0 = g x0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- f x0 < g x0
      have hev : H =ᶠ[𝓝 x0] g := by
        filter_upwards [hf.continuousAt.eventually_lt hg.continuousAt hlt] with x hx
        exact max_eq_right (le_of_lt hx)
      have hdiff : DifferentiableAt ℝ H x0 := hg.differentiableAt.congr_of_eventuallyEq hev
      exact hnot hdiff
    · -- g x0 < f x0
      have hev : H =ᶠ[𝓝 x0] f := by
        filter_upwards [hg.continuousAt.eventually_lt hf.continuousAt hgt] with x hx
        exact max_eq_left (le_of_lt hx)
      have hdiff : DifferentiableAt ℝ H x0 := hf.differentiableAt.congr_of_eventuallyEq hev
      exact hnot hdiff
  refine ⟨hEq, ?_⟩
  intro hL
  have hH0 : H x0 = f x0 := by
    have : max (f x0) (g x0) = f x0 := by
      rw [← hEq]
      exact max_self _
    simpa [H] using this
  have hslope_f : Tendsto (slope f x0) (𝓝[≠] x0) (𝓝 Lf) :=
    (hasDerivAt_iff_tendsto_slope.mp hf)
  have hslope_g : Tendsto (slope g x0) (𝓝[≠] x0) (𝓝 Lf) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hg)
    simpa [hL] using h
  have hmax : Tendsto (fun x => max (slope f x0 x) (slope g x0 x))
      (𝓝[≠] x0) (𝓝 Lf) := by
    have h := Filter.Tendsto.max hslope_f hslope_g
    simpa using h
  have hmin : Tendsto (fun x => min (slope f x0 x) (slope g x0 x))
      (𝓝[≠] x0) (𝓝 Lf) := by
    have h := Filter.Tendsto.min hslope_f hslope_g
    simpa using h
  have hright_eq : slope H x0 =ᶠ[𝓝[>] x0]
      (fun x => max (slope f x0 x) (slope g x0 x)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x0 < x := hx
    have hden : 0 < x - x0 := by linarith
    rw [slope_def_field, slope_def_field, slope_def_field]
    have hHx : H x - H x0 = max (f x - f x0) (g x - f x0) := by
      have h1 : H x - H x0 = max (f x) (g x) - f x0 := by
        simp [H, hH0]
      rw [h1, max_sub_sub_eq]
    rw [hHx, max_div_pos _ _ _ hden]
    congr 1
    rw [hEq]
  have hleft_eq : slope H x0 =ᶠ[𝓝[<] x0]
      (fun x => min (slope f x0 x) (slope g x0 x)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x < x0 := hx
    have hden : x - x0 < 0 := by linarith
    rw [slope_def_field, slope_def_field, slope_def_field]
    have hHx : H x - H x0 = max (f x - f x0) (g x - f x0) := by
      have h1 : H x - H x0 = max (f x) (g x) - f x0 := by
        simp [H, hH0]
      rw [h1, max_sub_sub_eq]
    rw [hHx, max_div_neg _ _ _ hden]
    congr 1
    rw [hEq]
  have hmono_pos : 𝓝[>] x0 ≤ 𝓝[≠] x0 :=
    nhdsWithin_mono x0 (by intro x hx; exact ne_of_gt (show x0 < x from hx))
  have hmono_neg : 𝓝[<] x0 ≤ 𝓝[≠] x0 :=
    nhdsWithin_mono x0 (by intro x hx; exact ne_of_lt (show x < x0 from hx))
  have hright : Tendsto (slope H x0) (𝓝[>] x0) (𝓝 Lf) :=
    (hmax.mono_left hmono_pos).congr' hright_eq.symm
  have hleft : Tendsto (slope H x0) (𝓝[<] x0) (𝓝 Lf) :=
    (hmin.mono_left hmono_neg).congr' hleft_eq.symm
  have hsup : Tendsto (slope H x0) (𝓝[>] x0 ⊔ 𝓝[<] x0) (𝓝 Lf) :=
    Filter.Tendsto.sup hright hleft
  have hset : Set.Ioi x0 ∪ Set.Iio x0 = {x : ℝ | x ≠ x0} := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact ne_of_gt hx
      · exact ne_of_lt hx
    · intro hx
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
  have hfilter : 𝓝[≠] x0 = 𝓝[>] x0 ⊔ 𝓝[<] x0 := by
    rw [← nhdsWithin_union x0 (Set.Ioi x0) (Set.Iio x0)]
    rw [hset]
    rfl
  rw [← hfilter] at hsup
  have hHas : HasDerivAt H Lf x0 := (hasDerivAt_iff_tendsto_slope.mpr hsup)
  exact hnot hHas.differentiableAt

theorem p6 : p6_stmt := p6_proof

end

end awesome_exams.ma101a.final.y2023_fall.p6
