module

public import awesome_exams.ma103.midterm.y2025_spring.p5.statement
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p5

open scoped Matrix

public section

theorem p5_a : p5_a_stmt := by
  intro A B c
  simp [Tmat, Matrix.transpose_add, Matrix.transpose_smul, add_add_add_comm]

private lemma matK_ne_zero : matK ≠ 0 := by
  intro h
  have h01 := congrArg (fun M => M 0 1) h
  norm_num [matK] at h01

private lemma span_matK_eq_kerT :
    Submodule.span ℝ (Set.range (![matK] : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)) = kerT := by
  rw [Set.range_unique]
  change Submodule.span ℝ {matK} = kerT
  ext A
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [kerT, LinearMap.mem_ker]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Tlin, Tmat, matK]
  · intro hA
    simp only [kerT, LinearMap.mem_ker] at hA
    have h00 := congrArg (fun M => M 0 0) hA
    have h01 := congrArg (fun M => M 0 1) hA
    have h11 := congrArg (fun M => M 1 1) hA
    simp [Tlin, Tmat] at h00 h01 h11
    refine ⟨A 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matK] <;> linarith

theorem p5_b : p5_b_stmt := by
  refine ⟨?_, span_matK_eq_kerT, ?_⟩
  · rw [linearIndependent_unique_iff]
    simpa using matK_ne_zero
  · rw [← span_matK_eq_kerT]
    have hrange : Set.range (![matK] : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) = {matK} := by
      rw [Set.range_unique]
      simp
    rw [hrange, show Submodule.span ℝ {matK} = ℝ ∙ matK from rfl]
    exact finrank_span_singleton matK_ne_zero

theorem p5_c : p5_c_stmt := by
  intro a b c d
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Tmat, Mrep, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  · intro j
    fin_cases j <;>
      ext i k <;>
      fin_cases i <;> fin_cases k <;>
      simp [Tmat, Mrep, basisV, v1, v2, v3, v4] <;> ring

theorem p5_d : p5_d_stmt := by
  intro A
  constructor
  · intro h
    have h00 := congrArg (fun M => M 0 0) h
    have h01 := congrArg (fun M => M 0 1) h
    have h10 := congrArg (fun M => M 1 0) h
    have h11 := congrArg (fun M => M 1 1) h
    simp at h00 h01 h10 h11
    refine ⟨A 0 1 - 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matA0, matK] <;> linarith
  · rintro ⟨t, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matA0, matK] <;> ring

end

end awesome_exams.ma103.midterm.y2025_spring.p5
