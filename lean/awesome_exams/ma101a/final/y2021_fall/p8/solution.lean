module

public import awesome_exams.ma101a.final.y2021_fall.p8.statement
import Mathlib.Analysis.Normed.Order.Lattice


set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2021_fall.p8

open Filter
open scoped Topology

public section

theorem p8 : p8_stmt := by
  intro a b f hab hS
  let S : Set ℝ := {x : ℝ | x ∈ Set.Icc a b ∧ f x = 0}
  have hS' : S.Infinite := by simpa [S] using hS
  have hsub : S ⊆ Set.Icc a b := fun x hx => hx.1
  obtain ⟨x0, hx0Icc, hAcc⟩ :=
    hS'.exists_accPt_cofinite_inf_principal_of_subset_isCompact
      (isCompact_Icc (a := a) (b := b)) hsub
  refine ⟨x0, hx0Icc, ?_⟩
  intro δ hδ
  change Set.Infinite (S ∩ Set.Ioo (x0 - δ) (x0 + δ) ∩ Set.Ioo a b)
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hδpos : 0 < δ / 2 := by linarith
  have hδlt : δ / 2 < δ := by linarith
  have hU_nhds : Set.Ioo (x0 - δ / 2) (x0 + δ / 2) ∈ 𝓝 x0 := by
    exact Ioo_mem_nhds (by linarith) (by linarith)
  have hUwith : Set.Ioo (x0 - δ / 2) (x0 + δ / 2) ∩ {x0}ᶜ ∈ 𝓝[≠] x0 := by
    rw [show 𝓝[≠] x0 = 𝓝 x0 ⊓ 𝓟 {x0}ᶜ from rfl]
    exact Filter.mem_inf_iff.mpr ⟨Set.Ioo (x0 - δ / 2) (x0 + δ / 2), hU_nhds,
      {x0}ᶜ, Filter.mem_principal_self {x0}ᶜ, rfl⟩
  have hFsub : S ∩ Set.Ioo (x0 - δ / 2) (x0 + δ / 2) ∩ {x0}ᶜ ⊆
      (S ∩ Set.Ioo (x0 - δ) (x0 + δ) ∩ Set.Ioo a b) ∪ {a, b} := by
    intro y hy
    rcases hy with ⟨⟨hyS, hyU⟩, _hyne⟩
    have hyS' : y ∈ Set.Icc a b ∧ f y = 0 := by simpa [S] using hyS
    have hyU' : x0 - δ / 2 < y ∧ y < x0 + δ / 2 := hyU
    have hyδ : y ∈ Set.Ioo (x0 - δ) (x0 + δ) :=
      ⟨by linarith [hyU'.1, hδlt], by linarith [hyU'.2, hδlt]⟩
    by_cases hyab : y ∈ Set.Ioo a b
    · exact Or.inl ⟨⟨hyS, hyδ⟩, hyab⟩
    · right
      have hmem : y = a ∨ y = b := by
        by_cases h1 : a < y
        · have h2 : ¬ y < b := fun h2 => hyab ⟨h1, h2⟩
          have hble : b ≤ y := le_of_not_gt h2
          exact Or.inr (le_antisymm hyS'.1.2 hble)
        · exact Or.inl (le_antisymm (le_of_not_gt h1) hyS'.1.1)
      rcases hmem with rfl | rfl
      · simp
      · simp
  have hpair : ({a, b} : Set ℝ).Finite := by simp
  have hFfin : (S ∩ Set.Ioo (x0 - δ / 2) (x0 + δ / 2) ∩ {x0}ᶜ).Finite :=
    (hfin.union hpair).subset hFsub
  have hmem : (Set.Ioo (x0 - δ / 2) (x0 + δ / 2) ∩ {x0}ᶜ) ∩
      (((S ∩ Set.Ioo (x0 - δ / 2) (x0 + δ / 2) ∩ {x0}ᶜ)ᶜ) ∩ S) ∈
      (𝓝[≠] x0 ⊓ (cofinite ⊓ 𝓟 S)) := by
    refine Filter.mem_inf_iff.mpr ⟨Set.Ioo (x0 - δ / 2) (x0 + δ / 2) ∩ {x0}ᶜ,
      hUwith, ((S ∩ Set.Ioo (x0 - δ / 2) (x0 + δ / 2) ∩ {x0}ᶜ)ᶜ) ∩ S, ?_, rfl⟩
    exact Filter.mem_inf_iff.mpr
      ⟨(S ∩ Set.Ioo (x0 - δ / 2) (x0 + δ / 2) ∩ {x0}ᶜ)ᶜ, hFfin.compl_mem_cofinite,
        S, Filter.mem_principal_self S, rfl⟩
  have hAcc_ne : (𝓝[≠] x0 ⊓ (cofinite ⊓ 𝓟 S)).NeBot := hAcc
  obtain ⟨y, hy⟩ := Filter.nonempty_of_mem hmem
  have hyF : y ∈ S ∩ Set.Ioo (x0 - δ / 2) (x0 + δ / 2) ∩ {x0}ᶜ :=
    ⟨⟨hy.2.2, hy.1.1⟩, hy.1.2⟩
  exact hy.2.1 hyF

end

end awesome_exams.ma101a.final.y2021_fall.p8
