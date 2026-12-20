module

public import awesome_exams.ma117.final.y2022_fall.p2_1.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.Normed.Order.Lattice

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p2_1

public section

theorem p2_1 : p2_1_stmt := by
  unfold p2_1_stmt
  have hcont : Continuous poly2_1 := by
    unfold poly2_1
    fun_prop
  have hroot1 : ∃ r : ℝ, r ∈ Set.Ioo (-1 : ℝ) 0 ∧ poly2_1 r = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Ioo (poly2_1 (-1)) (poly2_1 0) := by
      norm_num [poly2_1]
    obtain ⟨r, hr, h0⟩ :=
      intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 0) hcont.continuousOn hmem
    exact ⟨r, hr, h0⟩
  have hroot2 : ∃ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ poly2_1 r = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Ioo (poly2_1 1) (poly2_1 0) := by
      norm_num [poly2_1]
    obtain ⟨r, hr, h0⟩ :=
      intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hmem
    exact ⟨r, hr, h0⟩
  have hroot3 : ∃ r : ℝ, r ∈ Set.Ioo (3 : ℝ) 4 ∧ poly2_1 r = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Ioo (poly2_1 3) (poly2_1 4) := by
      norm_num [poly2_1]
    obtain ⟨r, hr, h0⟩ :=
      intermediate_value_Ioo (by norm_num : (3 : ℝ) ≤ 4) hcont.continuousOn hmem
    exact ⟨r, hr, h0⟩
  obtain ⟨r1, hr1mem, hr1zero⟩ := hroot1
  obtain ⟨r2, hr2mem, hr2zero⟩ := hroot2
  obtain ⟨r3, hr3mem, hr3zero⟩ := hroot3
  have hr12 : r1 < r2 := by linarith [hr1mem.2, hr2mem.1]
  have hr23 : r2 < r3 := by linarith [hr2mem.2, hr3mem.1]
  refine ⟨r1, r2, r3, hr12, hr23, ?_⟩
  intro x
  constructor
  · intro hx
    by_contra hnot
    simp only [not_or] at hnot
    obtain ⟨hx1, hx2, hx3⟩ := hnot
    let P : Polynomial ℝ := Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + Polynomial.X + 1
    have heval : ∀ z : ℝ, P.eval z = poly2_1 z := by
      intro z
      simp [P, poly2_1]
    have hP0 : P ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval 0) h
      simp [P] at this
    have hdeg : P.natDegree ≤ 3 := by
      dsimp only [P]
      compute_degree!
    let Z : Finset ℝ := {r1, r2, r3, x}
    have hcard : Z.card = 4 := by
      have h12 : r1 ≠ r2 := ne_of_lt hr12
      have h13 : r1 ≠ r3 := ne_of_lt (lt_trans hr12 hr23)
      have h23 : r2 ≠ r3 := ne_of_lt hr23
      have h1x : r1 ≠ x := Ne.symm hx1
      have h2x : r2 ≠ x := Ne.symm hx2
      have h3x : r3 ≠ x := Ne.symm hx3
      simp [Z, h12, h13, h23, h1x, h2x, h3x]
    have hsub : Z.val ⊆ P.roots := by
      intro z hz
      have hzZ : z ∈ Z := by simpa using hz
      have hz0 : poly2_1 z = 0 := by
        simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hzZ
        rcases hzZ with rfl | rfl | rfl | rfl
        · exact hr1zero
        · exact hr2zero
        · exact hr3zero
        · exact hx
      rw [Polynomial.mem_roots hP0]
      simp only [Polynomial.IsRoot, heval z]
      exact hz0
    have hle := Polynomial.card_le_degree_of_subset_roots hsub
    rw [hcard] at hle
    omega
  · rintro (rfl | rfl | rfl)
    · exact hr1zero
    · exact hr2zero
    · exact hr3zero

end

end awesome_exams.ma117.final.y2022_fall.p2_1
