module

public import awesome_exams.ma127.final.y2023_fall.p4.statement

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_fall.p4

public section

private lemma deriv_rpow_two (a : ℝ) :
    HasDerivAt (fun t : ℝ => (2 : ℝ) ^ (a + t)) ((2 : ℝ) ^ a * Real.log 2) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => a + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  have hmul : HasDerivAt (fun t : ℝ => Real.log 2 * (a + t)) (Real.log 2) 0 := by
    have h := hlin.const_mul (Real.log 2)
    simpa using h
  have hexp := hmul.exp
  have hexp' : HasDerivAt (fun t : ℝ => Real.exp (Real.log 2 * (a + t)))
      (Real.exp (Real.log 2 * a) * Real.log 2) 0 := by
    convert hexp using 1
    rw [show a + (0 : ℝ) = a by ring]
  have hfun : (fun t : ℝ => (2 : ℝ) ^ (a + t)) =
      fun t : ℝ => Real.exp (Real.log 2 * (a + t)) := by
    funext t
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hfun]
  convert hexp' using 1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma G4_point4_zero : G4 point4 = 0 := by
  simp [G4, point4]
  norm_num

private lemma partial4_point4_0 : partial4 G4 0 point4 = 1 + 2 * Real.log 2 := by
  unfold partial4
  have hfun : (fun t : ℝ => G4 (Function.update point4 0 (point4 0 + t))) =
      fun t : ℝ => t - 2 + (2 : ℝ) ^ (1 + t) := by
    funext t
    simp [G4, point4, Function.update]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => t - 2) 1 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).sub_const (2 : ℝ)
    simpa using h
  have hpow := deriv_rpow_two 1
  have h := hlin.add hpow
  convert h.deriv using 1
  norm_num

private lemma partial4_point4_1 : partial4 G4 1 point4 = 1 + 2 * Real.log 2 := by
  unfold partial4
  have hfun : (fun t : ℝ => G4 (Function.update point4 1 (point4 1 + t))) =
      fun t : ℝ => t - 2 + (2 : ℝ) ^ (1 + t) := by
    funext t
    simp [G4, point4, Function.update]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => t - 2) 1 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).sub_const (2 : ℝ)
    simpa using h
  have hpow := deriv_rpow_two 1
  have h := hlin.add hpow
  convert h.deriv using 1
  norm_num

private lemma partial4_point4_2 : partial4 G4 2 point4 = 1 := by
  unfold partial4
  have hfun : (fun t : ℝ => G4 (Function.update point4 2 (point4 2 + t))) =
      fun t : ℝ => t := by
    funext t
    simp [G4, point4, Function.update]
    ring
  rw [hfun]
  have h : HasDerivAt (fun t : ℝ => t) (1 : ℝ) 0 :=
    show HasDerivAt id (1 : ℝ) 0 from hasDerivAt_id (0 : ℝ)
  exact h.deriv

private lemma gradG4_point4_eq :
    gradG4 point4 = ![1 + 2 * Real.log 2, 1 + 2 * Real.log 2, 1] := by
  funext i
  fin_cases i <;>
    simp [gradG4, partial4_point4_0, partial4_point4_1, partial4_point4_2]

private lemma tangentPlane4_eq : ∀ q : P3, q ∈ tangentPlane4 ↔
    (1 + 2 * Real.log 2) * (q 0 - 1) +
        (1 + 2 * Real.log 2) * (q 1 - 1) + (q 2 - 1) = 0 := by
  intro q
  unfold tangentPlane4
  rw [gradG4_point4_eq]
  simp [Fin.sum_univ_three, point4]

private lemma normalLine4_eq : ∀ q : P3, q ∈ normalLine4 ↔
    ∃ t : ℝ,
      q 0 = 1 + t * (1 + 2 * Real.log 2) ∧
        q 1 = 1 + t * (1 + 2 * Real.log 2) ∧
          q 2 = 1 + t := by
  intro q
  unfold normalLine4
  rw [gradG4_point4_eq]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_, ?_, ?_⟩
    · simpa [point4] using ht 0
    · simpa [point4] using ht 1
    · simpa [point4] using ht 2
  · rintro ⟨t, h0, h1, h2⟩
    refine ⟨t, ?_⟩
    intro i
    fin_cases i
    · simpa [point4] using h0
    · simpa [point4] using h1
    · simpa [point4] using h2

theorem p4 : p4_stmt := by
  unfold p4_stmt
  exact ⟨G4_point4_zero, gradG4_point4_eq, tangentPlane4_eq, normalLine4_eq⟩

end

end awesome_exams.ma127.final.y2023_fall.p4
