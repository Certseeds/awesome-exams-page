module

public import awesome_exams.ma102a.midterm.y2025_spring.p1_5.statement

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_5

open Metric Set

public section

private lemma e_closed (n : ℕ) : IsClosed (E n) := by
  have hcont : Continuous (fun x : Fin n → ℝ => ∏ i : Fin n, x i) := by
    fun_prop
  exact isClosed_eq hcont continuous_const

private lemma e_interior (n : ℕ) (_hn : 2 ≤ n) : interior (E n) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hex : ∀ i : Fin n, ∃ c : ℝ, c ≠ 0 ∧ dist c (p i) < r := by
    intro i
    by_cases h : p i - r / 6 = 0
    · refine ⟨p i + r / 6, ?_, ?_⟩
      · intro heq
        linarith
      · rw [Real.dist_eq]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · refine ⟨p i - r / 6, h, ?_⟩
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  choose c hc using hex
  have hq : c ∈ Metric.ball p r := by
    rw [mem_ball, dist_pi_lt_iff hr]
    intro i
    exact (hc i).2
  have hmem : c ∈ E n := interior_subset (hball hq)
  have hprod : (∏ i : Fin n, c i) = 0 := hmem
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => (hc i).1)) hprod

private lemma e_derived (n : ℕ) (hn : 2 ≤ n) : derivedSet (E n) = E n := by
  apply Set.Subset.antisymm
  · intro p hp
    exact (e_closed n).closure_subset (derivedSet_subset_closure (E n) hp)
  · intro p hp
    have hprod : (∏ i : Fin n, p i) = 0 := hp
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
    obtain ⟨k, hkj⟩ : ∃ k : Fin n, k ≠ j := by
      by_cases h : j.val = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro heq
        have hv : (1 : ℕ) = j.val := congrArg Fin.val heq
        omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        intro heq
        have hv : (0 : ℕ) = j.val := congrArg Fin.val heq
        omega
    rw [mem_derivedSet, accPt_iff_nhds]
    intro U hU
    obtain ⟨r, hr, hUr⟩ := Metric.mem_nhds_iff.mp hU
    let δ : ℝ := min (r / 2) (1 / 4)
    have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδlt : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let q : Fin n → ℝ := fun i => if i = k then p i + δ else p i
    have hqball : q ∈ ball p r := by
      rw [mem_ball, dist_pi_lt_iff hr]
      intro i
      by_cases hi : i = k
      · subst hi
        simp only [q, ite_true, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδpos]
        exact hδlt
      · simp [q, hi, hr]
    have hqE : q ∈ E n := by
      change (∏ i : Fin n, q i) = 0
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      have hjk : j ≠ k := Ne.symm hkj
      simp [q, hjk, hj]
    refine ⟨q, ⟨hUr hqball, hqE⟩, ?_⟩
    intro heq
    have hk := congrFun heq k
    simp only [q, ite_true] at hk
    linarith

set_option linter.dupNamespace false in
theorem p1_5 : p1_5_stmt := by
  intro n hn
  have hcl : closure (E n) = E n := (e_closed n).closure_eq
  have hint : interior (E n) = ∅ := e_interior n hn
  have hder : derivedSet (E n) = E n := e_derived n hn
  refine ⟨hint, hder, hcl, ?_⟩
  rw [frontier, hcl, hint, Set.sdiff_empty]

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_5
