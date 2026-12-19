module

public import awesome_exams.ma102a.final.y2023_spring.p7.statement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.MetricSpace.ProperSpace.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2023_spring.p7

open Set Filter
open scoped Topology

public section

/-! # 第 7 题解答 -/

private lemma Rect.area_nonneg {r : Rect} (hr : r.Valid) : 0 ≤ r.area := by
  unfold Rect.area Rect.Valid at *
  exact mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2)

private lemma closedRect_injective (δ : ℝ) :
    Function.Injective (fun p : P2 => closedRect p δ) := by
  intro p q h
  apply Prod.ext
  · have hx : p.1 - δ = q.1 - δ := by
      have := congrArg (fun r : Rect => r.x1) h
      simpa [closedRect] using this
    linarith
  · have hy : p.2 - δ = q.2 - δ := by
      have := congrArg (fun r : Rect => r.y1) h
      simpa [closedRect] using this
    linarith

private lemma closedRect_valid (c : P2) {δ : ℝ} (hδ : 0 ≤ δ) :
    (closedRect c δ).Valid := by
  unfold Rect.Valid closedRect
  simp only
  constructor <;> linarith

private lemma closedRect_area (c : P2) (δ : ℝ) :
    (closedRect c δ).area = 4 * δ ^ 2 := by
  unfold Rect.area closedRect
  simp only
  ring

private lemma closedRect_area_nonneg (c : P2) {δ : ℝ} (_hδ : 0 ≤ δ) :
    0 ≤ (closedRect c δ).area := by
  rw [closedRect_area]
  positivity

private lemma mem_closedRect_self (c : P2) {δ : ℝ} (hδ : 0 ≤ δ) :
    c ∈ (closedRect c δ).points := by
  unfold Rect.points closedRect
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma openSquare_subset_closedRect (c : P2) {δ : ℝ} (_hδ : 0 ≤ δ) :
    openSquare c δ ⊆ (closedRect c δ).points := by
  intro x hx
  have hx1 := abs_lt.mp hx.1
  have hx2 := abs_lt.mp hx.2
  unfold Rect.points closedRect
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]

private lemma openSquare_open (c : P2) (δ : ℝ) :
    IsOpen (openSquare c δ) := by
  unfold openSquare
  have h1 : Continuous fun q : P2 => |q.1 - c.1| :=
    (continuous_fst.sub continuous_const).abs
  have h2 : Continuous fun q : P2 => |q.2 - c.2| :=
    (continuous_snd.sub continuous_const).abs
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

private lemma sum_image_closedRect (F : Finset P2) (δ : ℝ) :
    (∑ r ∈ F.image (fun p : P2 => closedRect p δ), Rect.area r) =
      (F.card : ℝ) * (4 * δ ^ 2) := by
  have hinj : Set.InjOn (fun p : P2 => closedRect p δ) (F : Set P2) :=
    (closedRect_injective δ).injOn
  rw [Finset.sum_image (f := Rect.area) hinj]
  simp only [closedRect_area]
  rw [Finset.sum_const]
  simp

theorem p7 : p7_stmt := by
  classical
  intro E hbounded _ hfin ε hε
  let F : Finset P2 := hfin.toFinset
  let m : ℕ := F.card
  let δ : ℝ := min (1 / 2) (ε / (16 * ((m : ℝ) + 1)))
  have hFmem : ∀ p : P2, p ∈ F ↔ p ∈ derivedSet E := fun p => hfin.mem_toFinset
  have hm1pos : 0 < (m : ℝ) + 1 := by positivity
  have hδpos : 0 < δ := by
    unfold δ
    rw [lt_min_iff]
    constructor
    · norm_num
    · apply div_pos hε
      positivity
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : δ ≤ ε / (16 * ((m : ℝ) + 1)) := min_le_right _ _
  let U : Set P2 := ⋃ p ∈ (F : Set P2), openSquare p δ
  have hUopen : IsOpen U := by
    change IsOpen (⋃ p ∈ (F : Set P2), openSquare p δ)
    apply isOpen_biUnion
    intro p _
    exact openSquare_open p δ
  let E0 : Set P2 := E \ U
  have hE0fin : E0.Finite := by
    by_contra hnotfin
    have hinf : E0.Infinite := Set.not_finite.mp hnotfin
    have hE0bounded : Bornology.IsBounded E0 :=
      hbounded.subset (fun x hx => hx.1)
    have hKcompact : IsCompact (closure E0) := hE0bounded.isCompact_closure
    obtain ⟨x, _, hxacc⟩ :=
      hinf.exists_accPt_of_subset_isCompact hKcompact subset_closure
    have hE0subE : E0 ⊆ E := fun y hy => hy.1
    have hxaccE : AccPt x (Filter.principal E) :=
      hxacc.mono (Filter.principal_mono.mpr hE0subE)
    have hxder : x ∈ derivedSet E := hxaccE
    have hxF : x ∈ F := (hFmem x).mpr hxder
    have hxU : x ∈ U := by
      exact Set.mem_iUnion₂.mpr ⟨x, hxF, by simp [openSquare, hδpos]⟩
    have hE0subUc : E0 ⊆ Uᶜ := fun y hy => hy.2
    have hUcClosed : IsClosed Uᶜ := hUopen.isClosed_compl
    have hxUc : x ∈ Uᶜ :=
      (isClosed_iff_accPt.mp hUcClosed) x
        (hxacc.mono (Filter.principal_mono.mpr hE0subUc))
    exact hxUc hxU
  let G : Finset P2 := hE0fin.toFinset
  let N : ℕ := G.card
  let η : ℝ := min (1 / 2) (ε / (8 * ((N : ℝ) + 1)))
  have hGmem : ∀ p : P2, p ∈ G ↔ p ∈ E0 := fun p => hE0fin.mem_toFinset
  have hN1pos : 0 < (N : ℝ) + 1 := by positivity
  have hηpos : 0 < η := by
    unfold η
    rw [lt_min_iff]
    constructor
    · norm_num
    · apply div_pos hε
      positivity
  have hηhalf : η ≤ 1 / 2 := min_le_left _ _
  have hηε : η ≤ ε / (8 * ((N : ℝ) + 1)) := min_le_right _ _
  let Rset : Finset Rect := F.image (fun p : P2 => closedRect p δ)
  let Gset : Finset Rect := G.image (fun p : P2 => closedRect p η)
  let s : Finset Rect := Rset ∪ Gset
  have hRvalid : ∀ r ∈ Rset, r.Valid := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨p, _, rfl⟩ := hr
    exact closedRect_valid p (le_of_lt hδpos)
  have hGvalid : ∀ r ∈ Gset, r.Valid := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨p, _, rfl⟩ := hr
    exact closedRect_valid p (le_of_lt hηpos)
  have hs_valid : ∀ r ∈ s, r.Valid := by
    intro r hr
    rw [Finset.mem_union] at hr
    rcases hr with hr | hr
    · exact hRvalid r hr
    · exact hGvalid r hr
  refine ⟨s, hs_valid, ?_, ?_⟩
  · intro x hxE
    by_cases hxU : x ∈ U
    · obtain ⟨p, hpF, hxSq⟩ := Set.mem_iUnion₂.mp hxU
      have hxF : p ∈ F := hpF
      have hxRect : x ∈ (closedRect p δ).points :=
        openSquare_subset_closedRect p (le_of_lt hδpos) hxSq
      have hrp : closedRect p δ ∈ s := by
        rw [show s = Rset ∪ Gset from rfl, Finset.mem_union]
        left
        exact Finset.mem_image.mpr ⟨p, hxF, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨closedRect p δ, hrp, hxRect⟩
    · have hxE0 : x ∈ E0 := ⟨hxE, hxU⟩
      have hxG : x ∈ G := (hGmem x).mpr hxE0
      have hxRect : x ∈ (closedRect x η).points :=
        mem_closedRect_self x (le_of_lt hηpos)
      have hrx : closedRect x η ∈ s := by
        rw [show s = Rset ∪ Gset from rfl, Finset.mem_union]
        right
        exact Finset.mem_image.mpr ⟨x, hxG, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨closedRect x η, hrx, hxRect⟩
  · have hRsum := sum_image_closedRect F δ
    have hGsum := sum_image_closedRect G η
    have hsum_union : (∑ r ∈ s, Rect.area r) ≤
        (∑ r ∈ Rset, Rect.area r) + (∑ r ∈ Gset, Rect.area r) := by
      change (∑ r ∈ Rset ∪ Gset, Rect.area r) ≤ _
      have hunion : Rset ∪ Gset = Rset ∪ (Gset \ Rset) := by
        rw [Finset.union_sdiff_self_eq_union]
      rw [hunion]
      rw [Finset.sum_union Finset.disjoint_sdiff]
      have hsub : ∑ r ∈ Gset \ Rset, Rect.area r ≤ ∑ r ∈ Gset, Rect.area r := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) ?_
        intro r hrG _
        rw [Finset.mem_image] at hrG
        obtain ⟨p, _, rfl⟩ := hrG
        exact closedRect_area_nonneg p (le_of_lt hηpos)
      linarith
    have hR_bound : (∑ r ∈ Rset, Rect.area r) < ε / 2 := by
      rw [hRsum]
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmsq : δ ^ 2 ≤ δ / 2 := by
        have hprod : δ * (δ - 1 / 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hδpos) (sub_nonpos.mpr hδhalf)
        nlinarith
      have h4δ : 4 * δ ^ 2 ≤ 2 * δ := by nlinarith
      have h2δ : 2 * δ ≤ ε / (8 * ((m : ℝ) + 1)) := by
        calc 2 * δ ≤ 2 * (ε / (16 * ((m : ℝ) + 1))) := by linarith [hδε]
          _ = ε / (8 * ((m : ℝ) + 1)) := by
              field_simp
              ring
      have hmlt : (m : ℝ) * (ε / (8 * ((m : ℝ) + 1))) < ε / 2 := by
        have hfrac : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
          rw [div_lt_one hm1pos]
          linarith
        have hfrac_nonneg : 0 ≤ (m : ℝ) / ((m : ℝ) + 1) :=
          div_nonneg hm_nonneg (le_of_lt hm1pos)
        have hcalc : (m : ℝ) * (ε / (8 * ((m : ℝ) + 1))) =
            ((m : ℝ) / ((m : ℝ) + 1)) * (ε / 8) := by
          field_simp [hm1pos.ne']
        rw [hcalc]
        have hε8pos : 0 < ε / 8 := by positivity
        have h1 : ((m : ℝ) / ((m : ℝ) + 1)) * (ε / 8) < 1 * (ε / 8) :=
          mul_lt_mul_of_pos_right hfrac hε8pos
        have h2 : (1 : ℝ) * (ε / 8) < ε / 2 := by linarith
        linarith
      have hle1 : (m : ℝ) * (4 * δ ^ 2) ≤ (m : ℝ) * (2 * δ) :=
        mul_le_mul_of_nonneg_left h4δ hm_nonneg
      have hle2 : (m : ℝ) * (2 * δ) ≤ (m : ℝ) * (ε / (8 * ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left h2δ hm_nonneg
      linarith
    have hG_bound : (∑ r ∈ Gset, Rect.area r) < ε / 2 := by
      rw [hGsum]
      have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hNsq : η ^ 2 ≤ η / 2 := by
        have hprod : η * (η - 1 / 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hηpos) (sub_nonpos.mpr hηhalf)
        nlinarith
      have h4η : 4 * η ^ 2 ≤ 2 * η := by nlinarith
      have h2η : 2 * η ≤ ε / (4 * ((N : ℝ) + 1)) := by
        calc 2 * η ≤ 2 * (ε / (8 * ((N : ℝ) + 1))) := by linarith [hηε]
          _ = ε / (4 * ((N : ℝ) + 1)) := by
              field_simp
              ring
      have hNlt : (N : ℝ) * (ε / (4 * ((N : ℝ) + 1))) < ε / 2 := by
        have hfrac : (N : ℝ) / ((N : ℝ) + 1) < 1 := by
          rw [div_lt_one hN1pos]
          linarith
        have hcalc : (N : ℝ) * (ε / (4 * ((N : ℝ) + 1))) =
            ((N : ℝ) / ((N : ℝ) + 1)) * (ε / 4) := by
          field_simp [hN1pos.ne']
        rw [hcalc]
        have hε4pos : 0 < ε / 4 := by positivity
        have h1 : ((N : ℝ) / ((N : ℝ) + 1)) * (ε / 4) < 1 * (ε / 4) :=
          mul_lt_mul_of_pos_right hfrac hε4pos
        have h2 : (1 : ℝ) * (ε / 4) < ε / 2 := by linarith
        linarith
      have hle1 : (N : ℝ) * (4 * η ^ 2) ≤ (N : ℝ) * (2 * η) :=
        mul_le_mul_of_nonneg_left h4η hN_nonneg
      have hle2 : (N : ℝ) * (2 * η) ≤ (N : ℝ) * (ε / (4 * ((N : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left h2η hN_nonneg
      linarith
    linarith

end

end awesome_exams.ma102a.final.y2023_spring.p7
