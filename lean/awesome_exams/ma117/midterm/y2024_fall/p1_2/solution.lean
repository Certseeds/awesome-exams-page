module

public import awesome_exams.ma117.midterm.y2024_fall.p1_2.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p1_2

open Polynomial

public section

private noncomputable def P12 : ℝ[X] := X ^ 3 - 2 * X ^ 2 - 3 * X + 3

private lemma P12_eval (x : ℝ) : P12.eval x = x ^ 3 - 2 * x ^ 2 - 3 * x + 3 := by
  simp [P12]

private lemma P12_natDegree : P12.natDegree = 3 := by
  unfold P12
  compute_degree!

private lemma P12_ne_zero : P12 ≠ 0 := by
  intro h
  have h2 := P12_natDegree
  rw [h] at h2
  simp at h2

private lemma root_mem_roots {x : ℝ} (hx : x ^ 3 = 2 * x ^ 2 + 3 * x - 3) :
    x ∈ P12.roots := by
  rw [Polynomial.mem_roots P12_ne_zero, Polynomial.IsRoot.def, P12_eval]
  linarith

private lemma exists_root_between {l r : ℝ} (hlr : l < r)
    (hl : l ^ 3 - 2 * l ^ 2 - 3 * l + 3 < 0)
    (hr : 0 < r ^ 3 - 2 * r ^ 2 - 3 * r + 3) :
    ∃ x ∈ Set.Ioo l r, x ^ 3 = 2 * x ^ 2 + 3 * x - 3 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - 2 * x ^ 2 - 3 * x + 3)
      (Set.Icc l r) := by fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (l ^ 3 - 2 * l ^ 2 - 3 * l + 3)
      (r ^ 3 - 2 * r ^ 2 - 3 * r + 3) := ⟨le_of_lt hl, le_of_lt hr⟩
  obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc (le_of_lt hlr) hcont hmem
  have hxval : x ^ 3 = 2 * x ^ 2 + 3 * x - 3 := by linarith
  have hxl : l < x := by
    refine lt_of_le_of_ne hxIcc.1 ?_
    rintro rfl
    linarith
  have hxr : x < r := by
    refine lt_of_le_of_ne hxIcc.2 ?_
    rintro rfl
    linarith
  exact ⟨x, ⟨hxl, hxr⟩, hxval⟩

private lemma exists_root_between' {l r : ℝ} (hlr : l < r)
    (hl : 0 < l ^ 3 - 2 * l ^ 2 - 3 * l + 3)
    (hr : r ^ 3 - 2 * r ^ 2 - 3 * r + 3 < 0) :
    ∃ x ∈ Set.Ioo l r, x ^ 3 = 2 * x ^ 2 + 3 * x - 3 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - 2 * x ^ 2 - 3 * x + 3)
      (Set.Icc l r) := by fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (r ^ 3 - 2 * r ^ 2 - 3 * r + 3)
      (l ^ 3 - 2 * l ^ 2 - 3 * l + 3) := ⟨le_of_lt hr, le_of_lt hl⟩
  obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc' (le_of_lt hlr) hcont hmem
  have hxval : x ^ 3 = 2 * x ^ 2 + 3 * x - 3 := by linarith
  have hxl : l < x := by
    refine lt_of_le_of_ne hxIcc.1 ?_
    rintro rfl
    linarith
  have hxr : x < r := by
    refine lt_of_le_of_ne hxIcc.2 ?_
    rintro rfl
    linarith
  exact ⟨x, ⟨hxl, hxr⟩, hxval⟩

theorem p1_2 : p1_2_stmt := by
  obtain ⟨a, hamem, ha⟩ :=
    exists_root_between (l := -2) (r := -1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b, hbmem, hb⟩ :=
    exists_root_between' (l := 0) (r := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c, hcmem, hc⟩ :=
    exists_root_between (l := 1) (r := 3) (by norm_num) (by norm_num) (by norm_num)
  have hab : a < b := by linarith [hamem.2, hbmem.1]
  have hbc : b < c := by linarith [hbmem.2, hcmem.1]
  refine ⟨a, b, c, hab, hbc, ha, hb, hc, ?_⟩
  intro x hx
  by_contra hnot
  push Not at hnot
  obtain ⟨hxa, hxb, hxc⟩ := hnot
  have hxmem : x ∈ P12.roots := root_mem_roots hx
  have hamem' : a ∈ P12.roots := root_mem_roots ha
  have hbmem' : b ∈ P12.roots := root_mem_roots hb
  have hcmem' : c ∈ P12.roots := root_mem_roots hc
  have hsub : ({a, b, c, x} : Finset ℝ) ⊆ P12.roots.toFinset := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, Multiset.mem_toFinset] at hy ⊢
    rcases hy with rfl | rfl | rfl | rfl
    · exact hamem'
    · exact hbmem'
    · exact hcmem'
    · exact hxmem
  have hcard : ({a, b, c, x} : Finset ℝ).card = 4 := by
    have habne : a ≠ b := ne_of_lt hab
    have hacne : a ≠ c := ne_of_lt (lt_trans hab hbc)
    have haxne : a ≠ x := hxa.symm
    have hbcne : b ≠ c := ne_of_lt hbc
    have hbxne : b ≠ x := hxb.symm
    have hcxne : c ≠ x := hxc.symm
    simp [Finset.card_insert_of_notMem, habne, hacne, haxne, hbcne, hbxne, hcxne]
  have h1 : ({a, b, c, x} : Finset ℝ).card ≤ P12.roots.toFinset.card :=
    Finset.card_le_card hsub
  have h2 : P12.roots.toFinset.card ≤ P12.roots.card := Multiset.toFinset_card_le _
  have h3 : P12.roots.card ≤ P12.natDegree := Polynomial.card_roots' P12
  rw [P12_natDegree] at h3
  omega

end

end awesome_exams.ma117.midterm.y2024_fall.p1_2
