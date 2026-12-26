module

public import awesome_exams.ma102a.midterm.y2025_spring.p1_3.statement

import Mathlib.Topology.Instances.Int
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_3

public section

private lemma lattice_isClosed : IsClosed E := by
  have hS : IsClosed (Set.range (fun z : ℤ => (z : ℝ))) :=
    Int.isClosedEmbedding_coe_real.isClosed_range
  exact hS.prod hS

private lemma int_eq_of_abs_lt_one {a b : ℤ} (h : |a - b| < 1) : a = b := by
  rw [abs_lt] at h
  omega

theorem p1_3 : p1_3_stmt := by
  have h_closed : IsClosed E := lattice_isClosed
  have h_closure : closure E = E := h_closed.closure_eq
  have h_interior : interior E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hpE : p ∈ E := interior_subset hp
    obtain ⟨m, hm⟩ := hpE.1
    dsimp only at hm
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hδ_pos : 0 < min (r / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
    have hδ_le : min (r / 2) (1 / 4) ≤ r / 2 := min_le_left _ _
    have hδ_lt1 : min (r / 2) (1 / 4) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hq_ball : ((p.1 + min (r / 2) (1 / 4)), p.2) ∈ Metric.ball p r := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hdx : |p.1 + min (r / 2) (1 / 4) - p.1| = min (r / 2) (1 / 4) := by
        rw [add_sub_cancel_left]
        exact abs_of_pos hδ_pos
      rw [hdx, sub_self, abs_zero, max_eq_left hδ_pos.le]
      linarith
    have hqE : ((p.1 + min (r / 2) (1 / 4)), p.2) ∈ E :=
      interior_subset (hball hq_ball)
    obtain ⟨k, hk⟩ := hqE.1
    dsimp only at hk
    have hkm : ((k - m : ℤ) : ℝ) = min (r / 2) (1 / 4) := by
      push_cast
      linarith
    have h1 : (0 : ℝ) < ((k - m : ℤ) : ℝ) := hkm.symm ▸ hδ_pos
    have h2 : ((k - m : ℤ) : ℝ) < 1 := hkm.symm ▸ hδ_lt1
    have h1' : (0 : ℤ) < k - m := by exact_mod_cast h1
    have h2' : (k - m : ℤ) < 1 := by exact_mod_cast h2
    omega
  have h_derived : derivedSet E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hp_closure : p ∈ closure E := derivedSet_subset_closure E hp
    have hpE : p ∈ E := h_closure ▸ hp_closure
    obtain ⟨m, hm⟩ := hpE.1
    obtain ⟨n, hn⟩ := hpE.2
    dsimp only at hm hn
    set U : Set (ℝ × ℝ) :=
      Set.Ioo (p.1 - 1 / 2) (p.1 + 1 / 2) ×ˢ Set.Ioo (p.2 - 1 / 2) (p.2 + 1 / 2) with hU_def
    have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
    have hpU : p ∈ U := by
      constructor <;> constructor <;> linarith
    obtain ⟨y, ⟨hyU, hyE⟩, hyne⟩ := accPt_iff_nhds.mp hp U (hU_open.mem_nhds hpU)
    have hyU' : y ∈ Set.Ioo (p.1 - 1 / 2) (p.1 + 1 / 2) ×ˢ
        Set.Ioo (p.2 - 1 / 2) (p.2 + 1 / 2) := hyU
    obtain ⟨a, ha⟩ := hyE.1
    obtain ⟨b, hb⟩ := hyE.2
    dsimp only at ha hb
    obtain ⟨⟨hy1l, hy1u⟩, ⟨hy2l, hy2u⟩⟩ := hyU'
    have hya : |(a : ℝ) - (m : ℝ)| < 1 := by
      rw [ha, hm]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have h1 : |a - m| < 1 := by exact_mod_cast hya
    have ham : a = m := int_eq_of_abs_lt_one h1
    have hyb : |(b : ℝ) - (n : ℝ)| < 1 := by
      rw [hb, hn]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have h2 : |b - n| < 1 := by exact_mod_cast hyb
    have hbn : b = n := int_eq_of_abs_lt_one h2
    apply hyne
    apply Prod.ext
    · rw [← ha, ← hm, ham]
    · rw [← hb, ← hn, hbn]
  have h_frontier : frontier E = E := by
    rw [frontier, h_closure, h_interior, Set.sdiff_empty]
  exact ⟨h_interior, h_derived, h_closure, h_frontier⟩

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_3
