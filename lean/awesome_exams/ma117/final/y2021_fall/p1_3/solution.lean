module

public import awesome_exams.ma117.final.y2021_fall.p1_3.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p1_3

open Filter Set
open scoped Topology

public section

private lemma left_lt_of_pos_deriv {f h : ℝ → ℝ} {x0 r y : ℝ}
    (hy : y ∈ Set.Ioo (x0 - r) x0) (hr : 0 < r)
    (hdiff : ∀ z ∈ Set.Ioo (x0 - r) (x0 + r), HasDerivAt f (h z) z)
    (hpos : ∀ z ∈ Set.Ioo (x0 - r) (x0 + r), z ≠ x0 → 0 < h z) :
    f y < f x0 := by
  have hab : y < x0 := hy.2
  have hcont : ContinuousOn f (Set.Icc y x0) := by
    intro z hz
    have hz_in : z ∈ Set.Ioo (x0 - r) (x0 + r) := by
      constructor <;> linarith [hz.1, hz.2, hy.1, hy.2, hr]
    exact (hdiff z hz_in).continuousAt.continuousWithinAt
  have hff' : ∀ z ∈ Set.Ioo y x0, HasDerivAt f (h z) z := by
    intro z hz
    exact hdiff z ⟨by linarith [hz.1, hy.1], by linarith [hz.2, hy.2, hr]⟩
  obtain ⟨c, hc, hceq⟩ :=
    exists_hasDerivAt_eq_slope (f := f) (f' := h) hab hcont hff'
  have hc_in : c ∈ Set.Ioo (x0 - r) (x0 + r) := by
    constructor <;> linarith [hc.1, hc.2, hy.1, hy.2, hr]
  have hcpos : 0 < h c := hpos c hc_in (by linarith [hc.2])
  have hdenpos : 0 < x0 - y := sub_pos.mpr hab
  have hmul : h c * (x0 - y) = f x0 - f y := by
    rw [hceq, div_mul_cancel₀ _ hdenpos.ne']
  have hprod : 0 < h c * (x0 - y) := mul_pos hcpos hdenpos
  linarith

private lemma right_gt_of_pos_deriv {f h : ℝ → ℝ} {x0 r y : ℝ}
    (hy : y ∈ Set.Ioo x0 (x0 + r)) (hr : 0 < r)
    (hdiff : ∀ z ∈ Set.Ioo (x0 - r) (x0 + r), HasDerivAt f (h z) z)
    (hpos : ∀ z ∈ Set.Ioo (x0 - r) (x0 + r), z ≠ x0 → 0 < h z) :
    f x0 < f y := by
  have hab : x0 < y := hy.1
  have hcont : ContinuousOn f (Set.Icc x0 y) := by
    intro z hz
    have hz_in : z ∈ Set.Ioo (x0 - r) (x0 + r) := by
      constructor <;> linarith [hz.1, hz.2, hy.1, hy.2, hr]
    exact (hdiff z hz_in).continuousAt.continuousWithinAt
  have hff' : ∀ z ∈ Set.Ioo x0 y, HasDerivAt f (h z) z := by
    intro z hz
    exact hdiff z ⟨by linarith [hz.1, hy.1, hr], by linarith [hz.2, hy.2]⟩
  obtain ⟨c, hc, hceq⟩ :=
    exists_hasDerivAt_eq_slope (f := f) (f' := h) hab hcont hff'
  have hc_in : c ∈ Set.Ioo (x0 - r) (x0 + r) := by
    constructor <;> linarith [hc.1, hc.2, hy.1, hy.2, hr]
  have hcpos : 0 < h c := hpos c hc_in (by linarith [hc.1])
  have hdenpos : 0 < y - x0 := sub_pos.mpr hab
  have hmul : h c * (y - x0) = f y - f x0 := by
    rw [hceq, div_mul_cancel₀ _ hdenpos.ne']
  have hprod : 0 < h c * (y - x0) := mul_pos hcpos hdenpos
  linarith

private lemma left_deriv_pos_of_deriv2_neg {f : ℝ → ℝ} {x0 r : ℝ}
    (hr : 0 < r) (hx0deriv : deriv f x0 = 0)
    (hdiff : ∀ z ∈ Set.Ioo (x0 - r) (x0 + r),
      DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ (deriv f) z)
    (hgneg : ∀ z ∈ Set.Ioo (x0 - r) x0, deriv (deriv f) z < 0) :
    ∀ y ∈ Set.Ioo (x0 - r) x0, 0 < deriv f y := by
  intro y hy
  have hcont : ContinuousOn (deriv f) (Set.Icc y x0) := by
    intro z hz
    have hz_in : z ∈ Set.Ioo (x0 - r) (x0 + r) := by
      constructor <;> linarith [hz.1, hz.2, hy.1, hy.2, hr]
    exact (hdiff z hz_in).2.continuousAt.continuousWithinAt
  have hff' : ∀ z ∈ Set.Ioo y x0, HasDerivAt (deriv f) (deriv (deriv f) z) z := by
    intro z hz
    have hz_in : z ∈ Set.Ioo (x0 - r) (x0 + r) := by
      constructor <;> linarith [hz.1, hz.2, hy.1, hy.2, hr]
    exact (hdiff z hz_in).2.hasDerivAt
  obtain ⟨c, hc, hceq⟩ :=
    exists_hasDerivAt_eq_slope (f := deriv f) (f' := deriv (deriv f)) hy.2 hcont hff'
  have hc_in : c ∈ Set.Ioo (x0 - r) x0 := ⟨by linarith [hc.1, hy.1], hc.2⟩
  have hg : deriv (deriv f) c < 0 := hgneg c hc_in
  have hdenpos : 0 < x0 - y := sub_pos.mpr hy.2
  have hmul : deriv (deriv f) c * (x0 - y) = deriv f x0 - deriv f y := by
    rw [hceq, div_mul_cancel₀ _ hdenpos.ne']
  have hprod : deriv (deriv f) c * (x0 - y) < 0 := mul_neg_of_neg_of_pos hg hdenpos
  linarith

private lemma right_deriv_pos_of_deriv2_pos {f : ℝ → ℝ} {x0 r : ℝ}
    (hr : 0 < r) (hx0deriv : deriv f x0 = 0)
    (hdiff : ∀ z ∈ Set.Ioo (x0 - r) (x0 + r),
      DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ (deriv f) z)
    (hgpos : ∀ z ∈ Set.Ioo x0 (x0 + r), 0 < deriv (deriv f) z) :
    ∀ y ∈ Set.Ioo x0 (x0 + r), 0 < deriv f y := by
  intro y hy
  have hcont : ContinuousOn (deriv f) (Set.Icc x0 y) := by
    intro z hz
    have hz_in : z ∈ Set.Ioo (x0 - r) (x0 + r) := by
      constructor <;> linarith [hz.1, hz.2, hy.1, hy.2, hr]
    exact (hdiff z hz_in).2.continuousAt.continuousWithinAt
  have hff' : ∀ z ∈ Set.Ioo x0 y, HasDerivAt (deriv f) (deriv (deriv f) z) z := by
    intro z hz
    have hz_in : z ∈ Set.Ioo (x0 - r) (x0 + r) := by
      constructor <;> linarith [hz.1, hz.2, hy.1, hy.2, hr]
    exact (hdiff z hz_in).2.hasDerivAt
  obtain ⟨c, hc, hceq⟩ :=
    exists_hasDerivAt_eq_slope (f := deriv f) (f' := deriv (deriv f)) hy.1 hcont hff'
  have hc_in : c ∈ Set.Ioo x0 (x0 + r) := ⟨hc.1, by linarith [hc.2, hy.2]⟩
  have hg : 0 < deriv (deriv f) c := hgpos c hc_in
  have hdenpos : 0 < y - x0 := sub_pos.mpr hy.1
  have hmul : deriv (deriv f) c * (y - x0) = deriv f y - deriv f x0 := by
    rw [hceq, div_mul_cancel₀ _ hdenpos.ne']
  have hprod : 0 < deriv (deriv f) c * (y - x0) := mul_pos hg hdenpos
  linarith

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt
  intro f x0 c hthird hc hf'0 hg0
  obtain ⟨⟨δ, hδpos, hdiffδ⟩, hgderiv⟩ := hthird
  have hslope : Tendsto (fun y : ℝ => deriv (deriv f) y / (y - x0))
      (𝓝[≠] x0) (𝓝 c) := by
    have ht := hgderiv.tendsto_slope
    convert ht using 1
    funext y
    rw [slope_def_field, hg0, sub_zero]
  have hev_slope : ∀ᶠ y : ℝ in 𝓝[≠] x0, 0 < deriv (deriv f) y / (y - x0) :=
    hslope.eventually (Ioi_mem_nhds hc)
  have hev_nhds : ∀ᶠ y : ℝ in 𝓝 x0, y ≠ x0 → 0 < deriv (deriv f) y / (y - x0) := by
    rw [eventually_nhdsWithin_iff] at hev_slope
    simpa [Set.mem_compl_iff, eq_comm] using hev_slope
  rw [Metric.eventually_nhds_iff] at hev_nhds
  obtain ⟨ε, hεpos, hεprop⟩ := hev_nhds
  let r : ℝ := min δ ε / 2
  have hrpos : 0 < r := by
    dsimp [r]
    exact half_pos (lt_min hδpos hεpos)
  have hrδ : r < δ := by
    have hmin : min δ ε ≤ δ := min_le_left δ ε
    dsimp [r]
    linarith
  have hrε : r < ε := by
    have hmin : min δ ε ≤ ε := min_le_right δ ε
    dsimp [r]
    linarith
  have hbig : ∀ z ∈ Set.Ioo (x0 - r) (x0 + r),
      DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ (deriv f) z := by
    intro z hz
    have hzδ : z ∈ Set.Ioo (x0 - δ) (x0 + δ) := by
      constructor <;> linarith [hz.1, hz.2, hrδ]
    exact hdiffδ z hzδ
  have hdist_lt : ∀ z ∈ Set.Ioo (x0 - r) (x0 + r), z ≠ x0 → dist z x0 < ε := by
    intro z hz hzne
    rw [Real.dist_eq]
    rcases lt_or_gt_of_ne hzne with hzlt | hzgt
    · rw [abs_of_neg (sub_neg.mpr hzlt)]
      linarith [hz.1, hrε]
    · rw [abs_of_pos (sub_pos.mpr hzgt)]
      linarith [hz.2, hrε]
  have hgneg : ∀ z ∈ Set.Ioo (x0 - r) x0, deriv (deriv f) z < 0 := by
    intro z hz
    have hzbig : z ∈ Set.Ioo (x0 - r) (x0 + r) := ⟨hz.1, by linarith [hz.2, hrpos]⟩
    have hne : z ≠ x0 := ne_of_lt hz.2
    have hslopepos := hεprop (hdist_lt z hzbig hne) hne
    have hden : z - x0 < 0 := sub_neg.mpr hz.2
    have hprod : deriv (deriv f) z =
        (deriv (deriv f) z / (z - x0)) * (z - x0) :=
      (div_mul_cancel₀ _ hden.ne).symm
    rw [hprod]
    exact mul_neg_of_pos_of_neg hslopepos hden
  have hgpos : ∀ z ∈ Set.Ioo x0 (x0 + r), 0 < deriv (deriv f) z := by
    intro z hz
    have hzbig : z ∈ Set.Ioo (x0 - r) (x0 + r) := ⟨by linarith [hz.1, hrpos], hz.2⟩
    have hne : z ≠ x0 := ne_of_gt hz.1
    have hslopepos := hεprop (hdist_lt z hzbig hne) hne
    have hden : 0 < z - x0 := sub_pos.mpr hz.1
    have hprod : deriv (deriv f) z =
        (deriv (deriv f) z / (z - x0)) * (z - x0) :=
      (div_mul_cancel₀ _ hden.ne').symm
    rw [hprod]
    exact mul_pos hslopepos hden
  have hleftpos : ∀ y ∈ Set.Ioo (x0 - r) x0, 0 < deriv f y :=
    left_deriv_pos_of_deriv2_neg hrpos hf'0 hbig hgneg
  have hrightpos : ∀ y ∈ Set.Ioo x0 (x0 + r), 0 < deriv f y :=
    right_deriv_pos_of_deriv2_pos hrpos hf'0 hbig hgpos
  have hpos_all : ∀ z ∈ Set.Ioo (x0 - r) (x0 + r), z ≠ x0 → 0 < deriv f z := by
    intro z hz hzne
    rcases lt_or_gt_of_ne hzne with hzlt | hzgt
    · exact hleftpos z ⟨hz.1, hzlt⟩
    · exact hrightpos z ⟨hzgt, hz.2⟩
  have hderiv_f : ∀ z ∈ Set.Ioo (x0 - r) (x0 + r), HasDerivAt f (deriv f z) z := by
    intro z hz
    exact (hbig z hz).1.hasDerivAt
  have hleft_lt : ∀ y ∈ Set.Ioo (x0 - r) x0, f y < f x0 := fun y hy =>
    left_lt_of_pos_deriv hy hrpos hderiv_f hpos_all
  have hright_gt : ∀ y ∈ Set.Ioo x0 (x0 + r), f x0 < f y := fun y hy =>
    right_gt_of_pos_deriv hy hrpos hderiv_f hpos_all
  constructor
  · intro hmin
    rw [IsLocalMin, IsMinFilter] at hmin
    rw [Metric.eventually_nhds_iff] at hmin
    obtain ⟨δ2, hδ2pos, hδ2prop⟩ := hmin
    let d : ℝ := min δ2 r
    have hdpos : 0 < d := lt_min hδ2pos hrpos
    let y : ℝ := x0 - d / 2
    have hydist : dist y x0 < δ2 := by
      rw [Real.dist_eq]
      have hyle : y - x0 = -(d / 2) := by dsimp [y]; ring
      rw [hyle, abs_neg, abs_of_pos (by positivity : 0 < d / 2)]
      have hle : d ≤ δ2 := min_le_left δ2 r
      linarith
    have hyleft : y ∈ Set.Ioo (x0 - r) x0 := by
      constructor
      · have hdler : d ≤ r := min_le_right δ2 r
        dsimp [y]
        linarith
      · dsimp [y]
        have : 0 < d / 2 := by positivity
        linarith
    have h1 := hδ2prop hydist
    have h2 := hleft_lt y hyleft
    linarith
  · intro hmax
    rw [IsLocalMax, IsMaxFilter] at hmax
    rw [Metric.eventually_nhds_iff] at hmax
    obtain ⟨δ2, hδ2pos, hδ2prop⟩ := hmax
    let d : ℝ := min δ2 r
    have hdpos : 0 < d := lt_min hδ2pos hrpos
    let y : ℝ := x0 + d / 2
    have hydist : dist y x0 < δ2 := by
      rw [Real.dist_eq]
      have hyle : y - x0 = d / 2 := by dsimp [y]; ring
      rw [hyle, abs_of_pos (by positivity : 0 < d / 2)]
      have hle : d ≤ δ2 := min_le_left δ2 r
      linarith
    have hyright : y ∈ Set.Ioo x0 (x0 + r) := by
      constructor
      · dsimp [y]
        have : 0 < d / 2 := by positivity
        linarith
      · have hdler : d ≤ r := min_le_right δ2 r
        dsimp [y]
        linarith
    have h1 := hδ2prop hydist
    have h2 := hright_gt y hyright
    linarith


end

end awesome_exams.ma117.final.y2021_fall.p1_3
