module

public import awesome_exams.ma117.final.y2022_fall.p8.statement
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p8

open Filter Set

public section


private lemma exists_positive_component {g : ℝ → ℝ}
    (hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg0 : g 0 = 0)
    (hghalf_pos : 0 < g (1 / 2))
    {c : ℝ} (hc1 : (1 / 2 : ℝ) < c) (hc2 : c < 1) (hgc : g c = 0) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < 1 / 2 ∧ 1 / 2 < β ∧ β ≤ c ∧
      g α = 0 ∧ g β = 0 ∧ ∀ x : ℝ, α < x → x < β → 0 < g x := by
  have hpre_closed : IsClosed (Set.Icc (0 : ℝ) 1 ∩ g ⁻¹' {(0 : ℝ)}) :=
    hgcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let ZL : Set ℝ := (Set.Icc (0 : ℝ) 1 ∩ g ⁻¹' {(0 : ℝ)}) ∩ Set.Icc (0 : ℝ) (1 / 2)
  have hZLclosed : IsClosed ZL := hpre_closed.inter isClosed_Icc
  have hZLsub : ZL ⊆ Set.Icc (0 : ℝ) (1 / 2) := Set.inter_subset_right
  have hZLcompact : IsCompact ZL := isCompact_Icc.of_isClosed_subset hZLclosed hZLsub
  have hZLne : ZL.Nonempty := by
    refine ⟨0, ?_⟩
    constructor
    · constructor
      · constructor <;> norm_num
      · simpa using hg0
    · constructor <;> norm_num
  obtain ⟨α, hαZL, hαmax⟩ := hZLcompact.exists_isMaxOn hZLne
    (f := id) continuous_id.continuousOn
  have hα0 : 0 ≤ α := hαZL.2.1
  have hαle : α ≤ 1 / 2 := hαZL.2.2
  have hαzero : g α = 0 := by simpa using hαZL.1.2
  have hαmax' : ∀ y ∈ ZL, y ≤ α := fun y hy => by
    have h := hαmax hy
    simpa using h
  have hαne : α ≠ 1 / 2 := by
    intro h
    have hhalfmem : (1 / 2 : ℝ) ∈ ZL := by
      rw [← h]
      exact hαZL
    have hz : g (1 / 2) = 0 := by simpa using hhalfmem.1.2
    linarith [hghalf_pos]
  have hαlt : α < 1 / 2 := lt_of_le_of_ne hαle hαne
  let ZR : Set ℝ := (Set.Icc (0 : ℝ) 1 ∩ g ⁻¹' {(0 : ℝ)}) ∩ Set.Icc (1 / 2 : ℝ) c
  have hZRclosed : IsClosed ZR := hpre_closed.inter isClosed_Icc
  have hZRsub : ZR ⊆ Set.Icc (1 / 2 : ℝ) c := Set.inter_subset_right
  have hIccRcompact : IsCompact (Set.Icc (1 / 2 : ℝ) c) := isCompact_Icc
  have hZRcompact : IsCompact ZR := hIccRcompact.of_isClosed_subset hZRclosed hZRsub
  have hZRne : ZR.Nonempty := by
    refine ⟨c, ?_⟩
    constructor
    · constructor
      · constructor <;> linarith [hc1, hc2]
      · simpa using hgc
    · constructor <;> linarith [hc1]
  obtain ⟨β, hβZR, hβmin⟩ := hZRcompact.exists_isMinOn hZRne
    (f := id) continuous_id.continuousOn
  have hβhalf : 1 / 2 ≤ β := hβZR.2.1
  have hβc : β ≤ c := hβZR.2.2
  have hβzero : g β = 0 := by simpa using hβZR.1.2
  have hβmin' : ∀ y ∈ ZR, β ≤ y := fun y hy => by
    have h := hβmin hy
    simpa using h
  have hβne : β ≠ 1 / 2 := by
    intro h
    have hhalfmem : (1 / 2 : ℝ) ∈ ZR := by
      rw [← h]
      exact hβZR
    have hz : g (1 / 2) = 0 := by simpa using hhalfmem.1.2
    linarith [hghalf_pos]
  have hβgt : 1 / 2 < β := lt_of_le_of_ne hβhalf (Ne.symm hβne)
  have hleft : ∀ x ∈ Set.Ioo α (1 / 2), 0 < g x := by
    intro x hx
    have hxα : α < x := hx.1
    have hxhalf : x < 1 / 2 := hx.2
    have hxIcc01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hxIcc0half : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, le_of_lt hxhalf⟩
    have hgxne : g x ≠ 0 := by
      intro hzero
      have hxZL : x ∈ ZL := ⟨⟨hxIcc01, by simpa using hzero⟩, hxIcc0half⟩
      have h := hαmax' x hxZL
      linarith
    by_contra hnot
    have hgxneg : g x < 0 := lt_of_le_of_ne (le_of_not_gt hnot) hgxne
    have hcont_sub : ContinuousOn g (Set.Icc x (1 / 2)) :=
      hgcont.mono (by intro y hy; constructor <;> linarith [hy.1, hy.2, hxIcc01.1, hxhalf])
    have hmem : (0 : ℝ) ∈ Set.Ioo (g x) (g (1 / 2)) := ⟨hgxneg, hghalf_pos⟩
    obtain ⟨z, hzmem, hz0⟩ := intermediate_value_Ioo (le_of_lt hxhalf) hcont_sub hmem
    have hzZL : z ∈ ZL := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · constructor
        · linarith [hzmem.1, hxIcc01.1]
        · linarith [hzmem.2, hxhalf]
      · simpa using hz0
      · constructor
        · linarith [hzmem.1, hxIcc01.1]
        · linarith [hzmem.2, hxhalf]
    have h := hαmax' z hzZL
    linarith [hzmem.1, hxα]
  have hright : ∀ x ∈ Set.Ioo (1 / 2) β, 0 < g x := by
    intro x hx
    have hxhalf : (1 / 2 : ℝ) < x := hx.1
    have hxβ : x < β := hx.2
    have hxIcc01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hβc, hc2]⟩
    have hxIccR : x ∈ Set.Icc (1 / 2 : ℝ) c := ⟨le_of_lt hxhalf, by linarith⟩
    have hgxne : g x ≠ 0 := by
      intro hzero
      have hxZR : x ∈ ZR := ⟨⟨hxIcc01, by simpa using hzero⟩, hxIccR⟩
      have h := hβmin' x hxZR
      linarith
    by_contra hnot
    have hgxneg : g x < 0 := lt_of_le_of_ne (le_of_not_gt hnot) hgxne
    have hcont_sub : ContinuousOn g (Set.Icc (1 / 2) x) :=
      hgcont.mono (by intro y hy; constructor <;> linarith [hy.1, hy.2, hxhalf, hxβ, hβc, hc2])
    have hmem : (0 : ℝ) ∈ Set.Ioo (g x) (g (1 / 2)) := ⟨hgxneg, hghalf_pos⟩
    obtain ⟨z, hzmem, hz0⟩ :=
      intermediate_value_Ioo' (le_of_lt hxhalf) hcont_sub hmem
    have hzZR : z ∈ ZR := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · constructor
        · linarith [hzmem.1]
        · linarith [hzmem.2, hxβ, hβc, hc2]
      · simpa using hz0
      · constructor
        · linarith [hzmem.1]
        · linarith [hzmem.2, hxβ]
    have h := hβmin' z hzZR
    linarith [hzmem.2, hxβ]
  refine ⟨α, β, hα0, hαlt, hβgt, hβc, hαzero, hβzero, ?_⟩
  intro x hxα hxβ
  rcases lt_trichotomy x (1 / 2) with hlt | heq | hgt
  · exact hleft x ⟨hxα, hlt⟩
  · rw [heq]
    exact hghalf_pos
  · exact hright x ⟨hgt, hxβ⟩

theorem p8_1 : p8_1_stmt := by
  unfold p8_1_stmt
  intro f hpre
  unfold Preconditions8 at hpre
  obtain ⟨hfcont, hfdiff, hf0, hf1, hfhalf⟩ := hpre
  let g : ℝ → ℝ := fun x => f x - x
  have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    dsimp only [g]
    exact hfcont.sub continuous_id.continuousOn
  have hgcont_half : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 1) :=
    hgcont.mono (by intro x hx; constructor <;> linarith [hx.1, hx.2])
  have hg_half : g (1 / 2) = 1 / 2 := by
    dsimp [g]
    rw [hfhalf]
    norm_num
  have hg_one : g 1 = -1 := by
    dsimp [g]
    rw [hf1]
    norm_num
  have hmem : (0 : ℝ) ∈ Set.Ioo (g 1) (g (1 / 2)) := by
    rw [hg_one, hg_half]
    norm_num
  obtain ⟨c, hc, hc0⟩ :=
    intermediate_value_Ioo' (by norm_num : (1 / 2 : ℝ) ≤ 1) hgcont_half hmem
  refine ⟨c, ?_⟩
  unfold IsC8
  refine ⟨hc.1, hc.2, ?_⟩
  dsimp [g] at hc0
  linarith

theorem p8_2 : p8_2_stmt := by
  unfold p8_2_stmt
  intro f hpre c hc
  unfold IsC8 at hc
  obtain ⟨hc1, hc2, hcf⟩ := hc
  unfold Preconditions8 at hpre
  obtain ⟨hfcont, hfdiff, hf0, hf1, hfhalf⟩ := hpre
  let g : ℝ → ℝ := fun x => f x - x
  have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    dsimp only [g]
    exact hfcont.sub continuous_id.continuousOn
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [hf0]
    norm_num
  have hghalf_pos : 0 < g (1 / 2) := by
    dsimp [g]
    rw [hfhalf]
    norm_num
  have hgc : g c = 0 := by
    dsimp [g]
    linarith [hcf]
  obtain ⟨α, β, hα0, hαlt, hβgt, hβc, hαzero, hβzero, hpos⟩ :=
    exists_positive_component hgcont hg0 hghalf_pos hc1 hc2 hgc
  intro k
  let H : ℝ → ℝ := fun x => g x * Real.exp (-k * x)
  have hαβmem : (1 / 2 : ℝ) ∈ Set.Icc α β :=
    ⟨le_of_lt hαlt, le_of_lt hβgt⟩
  have hHcont : ContinuousOn H (Set.Icc α β) := by
    have hgsub : ContinuousOn g (Set.Icc α β) :=
      hgcont.mono (by intro x hx; constructor <;> linarith [hx.1, hx.2, hα0, hβc, hc2])
    have hexp_cont : Continuous (fun x : ℝ => Real.exp (-k * x)) := by fun_prop
    exact hgsub.mul hexp_cont.continuousOn
  have hIccCompact : IsCompact (Set.Icc α β) := isCompact_Icc
  have hIccNe : (Set.Icc α β).Nonempty := ⟨1 / 2, hαβmem⟩
  obtain ⟨ξ, hξIcc, hξmax⟩ := hIccCompact.exists_isMaxOn hIccNe hHcont
  have hHhalf : 0 < H (1 / 2) := by
    dsimp [H]
    exact mul_pos hghalf_pos (Real.exp_pos _)
  have hHξpos : 0 < H ξ := lt_of_lt_of_le hHhalf (hξmax hαβmem)
  have hHα : H α = 0 := by
    dsimp [H]
    rw [hαzero]
    ring
  have hHβ : H β = 0 := by
    dsimp [H]
    rw [hβzero]
    ring
  have hξneα : ξ ≠ α := by
    intro h
    have : H ξ = 0 := by rw [h, hHα]
    linarith [hHξpos, this]
  have hξneβ : ξ ≠ β := by
    intro h
    have : H ξ = 0 := by rw [h, hHβ]
    linarith [hHξpos, this]
  have hαξ : α < ξ := lt_of_le_of_ne hξIcc.1 (Ne.symm hξneα)
  have hξβ : ξ < β := lt_of_le_of_ne hξIcc.2 hξneβ
  have hlocmax : IsLocalMax H ξ := hξmax.isLocalMax (Icc_mem_nhds hαξ hξβ)
  have hderivH0 : deriv H ξ = 0 := hlocmax.deriv_eq_zero
  have hξIoo : ξ ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [hα0, hβc, hc2]
  have hf_at : DifferentiableAt ℝ f ξ :=
    hfdiff.differentiableAt (isOpen_Ioo.mem_nhds hξIoo)
  have hg_has : HasDerivAt g (deriv f ξ - 1) ξ := by
    dsimp only [g]
    exact (hf_at.hasDerivAt).sub (hasDerivAt_id ξ)
  have hlin : HasDerivAt (fun y : ℝ => (-k) * y) (-k) ξ := by
    have h := HasDerivAt.const_mul (-k : ℝ) (hasDerivAt_id ξ)
    simpa using h
  have hexp_deriv : HasDerivAt (fun x : ℝ => Real.exp (-k * x))
      (Real.exp (-k * ξ) * (-k)) ξ := hlin.exp
  have hH_has0 := hg_has.mul hexp_deriv
  have hH_has : HasDerivAt H (((deriv f ξ - 1) - k * g ξ) *
      Real.exp (-k * ξ)) ξ := by
    convert hH_has0 using 1
    ring
  have hprod0 : ((deriv f ξ - 1) - k * g ξ) * Real.exp (-k * ξ) = 0 := by
    rw [← hH_has.deriv, hderivH0]
  have hEne : Real.exp (-k * ξ) ≠ 0 := (Real.exp_pos _).ne'
  have hmain : (deriv f ξ - 1) - k * g ξ = 0 :=
    (mul_eq_zero.mp hprod0).resolve_right hEne
  have hξ0 : 0 < ξ := by linarith [hα0, hαξ]
  have hξc : ξ < c := lt_of_lt_of_le hξβ hβc
  have hg_pos : 0 < g ξ := hpos ξ hαξ hξβ
  refine ⟨ξ, hξ0, hξc, ?_⟩
  have habs : |f ξ - ξ| = g ξ := by
    have hfg : f ξ - ξ = g ξ := rfl
    rw [hfg]
    exact abs_of_pos hg_pos
  rw [habs]
  linarith [hmain]

theorem p8 : p8_stmt := ⟨p8_1, p8_2⟩


end

end awesome_exams.ma117.final.y2022_fall.p8
