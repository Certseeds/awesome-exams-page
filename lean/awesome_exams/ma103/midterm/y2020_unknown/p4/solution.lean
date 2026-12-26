module

public import awesome_exams.ma103.midterm.y2020_unknown.p4.statement
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p4

open scoped Matrix

public section

private lemma colBasis_li : LinearIndependent ℝ colBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp [colBasis, Fin.sum_univ_two] at h0 h1 h2
  fin_cases i <;> simp_all

private lemma nullBasis_li : LinearIndependent ℝ nullBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  have h4 := congrFun hg 4
  simp [nullBasis, Fin.sum_univ_three] at h0 h1 h2 h3 h4
  fin_cases i <;> simp_all

private lemma rowBasis_li : LinearIndependent ℝ rowBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h3 := congrFun hg 3
  simp [rowBasis, Fin.sum_univ_two] at h0 h1 h3
  fin_cases i <;> simp_all

private lemma leftNullBasis_li : LinearIndependent ℝ leftNullBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  simp [leftNullBasis] at h0
  fin_cases i
  simp_all

private lemma colBasis_span : Submodule.span ℝ (Set.range colBasis) =
    LinearMap.range (Matrix.mulVecLin matA) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    fin_cases i
    · refine ⟨![0, 1, 0, 0, 0], ?_⟩
      ext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, colBasis, matA]
    · refine ⟨![0, 0, 0, 1, 0], ?_⟩
      ext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, colBasis, matA]
  · intro w hw
    rw [LinearMap.mem_range] at hw
    obtain ⟨x, hx⟩ := hw
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![x 1 + 2 * x 2 - 2 * x 4, x 3 + 2 * x 4], ?_⟩
    rw [← hx]
    ext j
    fin_cases j <;>
      simp [colBasis, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Fin.sum_univ_five, matA] <;> ring

private lemma nullBasis_span : Submodule.span ℝ (Set.range nullBasis) =
    LinearMap.ker (Matrix.mulVecLin matA) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    change _ ∈ LinearMap.ker (Matrix.mulVecLin matA)
    rw [LinearMap.mem_ker]
    fin_cases i <;> ext j <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, nullBasis, matA] <;> norm_num
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    have h0 := congrFun hv 0
    have h2 := congrFun hv 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, matA] at h0 h2
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![v 0, v 2, v 4], ?_⟩
    ext j
    fin_cases j <;> simp [nullBasis, Fin.sum_univ_three] <;> linarith

private lemma rowBasis_span : Submodule.span ℝ (Set.range rowBasis) =
    LinearMap.range (Matrix.mulVecLin matAᵀ) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    change _ ∈ LinearMap.range (Matrix.mulVecLin matAᵀ)
    rw [LinearMap.mem_range]
    fin_cases i
    · refine ⟨![1, 0, 0], ?_⟩
      ext j
      fin_cases j <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rowBasis, matA]
    · refine ⟨![0, 0, 1], ?_⟩
      ext j
      fin_cases j <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rowBasis, matA]
  · intro w hw
    rw [LinearMap.mem_range] at hw
    obtain ⟨y, hy⟩ := hw
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![y 0 + y 1, y 1 + y 2], ?_⟩
    rw [← hy]
    ext j
    fin_cases j <;>
      simp [rowBasis, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Fin.sum_univ_three, matA] <;>
      ring

private lemma leftNullBasis_span : Submodule.span ℝ (Set.range leftNullBasis) =
    LinearMap.ker (Matrix.mulVecLin matAᵀ) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    change _ ∈ LinearMap.ker (Matrix.mulVecLin matAᵀ)
    rw [LinearMap.mem_ker]
    fin_cases i
    ext j
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, leftNullBasis, matA] <;> norm_num
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    have h1 := congrFun hv 1
    have h3 := congrFun hv 3
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matA] at h1 h3
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![v 0], ?_⟩
    ext j
    fin_cases j <;> simp [leftNullBasis] <;> linarith

set_option linter.dupNamespace false in
theorem p4_1 : p4_1_stmt := ⟨colBasis_li, colBasis_span⟩

set_option linter.dupNamespace false in
theorem p4_2 : p4_2_stmt := ⟨nullBasis_li, nullBasis_span⟩

set_option linter.dupNamespace false in
theorem p4_3 : p4_3_stmt := ⟨rowBasis_li, rowBasis_span⟩

set_option linter.dupNamespace false in
theorem p4_4 : p4_4_stmt := ⟨leftNullBasis_li, leftNullBasis_span⟩

set_option linter.dupNamespace false in
theorem p4 : p4_stmt := ⟨p4_1, p4_2, p4_3, p4_4⟩

end

end awesome_exams.ma103.midterm.y2020_unknown.p4
