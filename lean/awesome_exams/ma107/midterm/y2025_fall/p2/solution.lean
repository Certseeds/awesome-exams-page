module

public import awesome_exams.ma107.midterm.y2025_fall.p2.statement
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p2

open scoped Matrix

public section

/-! ## 第 2(i) 题：三组显式基 -/

private lemma nullBasis_linearIndependent : LinearIndependent ℝ nullBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  have h0 := congrFun hg 0
  simp [nullBasis] at h0
  simpa using h0

private lemma rowBasis_linearIndependent : LinearIndependent ℝ rowBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp [rowBasis, Fin.sum_univ_three] at h0 h1 h2
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

private lemma colBasis_linearIndependent : LinearIndependent ℝ colBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp [colBasis, Fin.sum_univ_three] at h0 h1 h2
  fin_cases i
  · change g 0 = 0
    linarith
  · change g 1 = 0
    linarith
  · change g 2 = 0
    linarith

private lemma nullBasis_span :
    Submodule.span ℝ (Set.range nullBasis) = nullSpace matA := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    change Matrix.mulVecLin matA (nullBasis 0) = 0
    rw [Matrix.mulVecLin_apply]
    ext k
    fin_cases k <;>
      simp [nullBasis, matA, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  · intro x hx
    change Matrix.mulVecLin matA x = 0 at hx
    rw [Matrix.mulVecLin_apply] at hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    have h2 := congrFun hx 2
    simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    refine ⟨fun _ => x 3 / 4, ?_⟩
    ext j
    fin_cases j <;> simp [nullBasis] <;> linarith

private lemma rowBasis_span :
    Submodule.span ℝ (Set.range rowBasis) = rowSpace matA := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    have hmem : rowBasis i ∈ Submodule.span ℝ (Set.range (fun k : Fin 3 => matA k)) := by
      apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
      fin_cases i
      · refine ⟨![1, -1, 1], ?_⟩
        ext j
        fin_cases j <;> norm_num [rowBasis, matA, Fin.sum_univ_three]
      · refine ⟨![3, -1, 5], ?_⟩
        ext j
        fin_cases j <;> norm_num [rowBasis, matA, Fin.sum_univ_three]
      · refine ⟨![1, 1, -1], ?_⟩
        ext j
        fin_cases j <;> norm_num [rowBasis, matA, Fin.sum_univ_three]
    exact hmem
  · rw [rowSpace, Submodule.span_le]
    rintro x ⟨i, rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    fin_cases i
    · refine ⟨![1/2, 0, 1/2], ?_⟩
      ext j
      fin_cases j <;> norm_num [rowBasis, matA, Fin.sum_univ_three]
    · refine ⟨![-1, 1/4, 1/4], ?_⟩
      ext j
      fin_cases j <;> norm_num [rowBasis, matA, Fin.sum_univ_three]
    · refine ⟨![-1/2, 1/4, -1/4], ?_⟩
      ext j
      fin_cases j <;> norm_num [rowBasis, matA, Fin.sum_univ_three]

private lemma colBasis_span :
    Submodule.span ℝ (Set.range colBasis) = colSpace matA := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    change colBasis i ∈ LinearMap.range (Matrix.mulVecLin matA)
    apply LinearMap.mem_range.mpr
    fin_cases i
    · refine ⟨Pi.single 0 1, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      ext k
      fin_cases k <;> simp [Matrix.col, colBasis, matA]
    · refine ⟨Pi.single 1 1, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      ext k
      fin_cases k <;> simp [Matrix.col, colBasis, matA]
    · refine ⟨Pi.single 2 1, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      ext k
      fin_cases k <;> simp [Matrix.col, colBasis, matA]
  · rw [colSpace, Matrix.range_mulVecLin, Submodule.span_le]
    rintro x ⟨j, rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    fin_cases j
    · refine ⟨![1, 0, 0], ?_⟩
      ext k
      fin_cases k <;> simp [colBasis, matA, Matrix.col, Fin.sum_univ_three]
    · refine ⟨![0, 1, 0], ?_⟩
      ext k
      fin_cases k <;> simp [colBasis, matA, Matrix.col, Fin.sum_univ_three]
    · refine ⟨![0, 0, 1], ?_⟩
      ext k
      fin_cases k <;> simp [colBasis, matA, Matrix.col, Fin.sum_univ_three]
    · refine ⟨![-1/2, 1/4, 3/4], ?_⟩
      ext k
      fin_cases k <;> simp [colBasis, matA, Matrix.col, Fin.sum_univ_three] <;> norm_num

theorem p2_1 : p2_1_stmt :=
  ⟨⟨nullBasis_linearIndependent, nullBasis_span⟩,
    ⟨rowBasis_linearIndependent, rowBasis_span⟩,
    ⟨colBasis_linearIndependent, colBasis_span⟩⟩

/-! ## 第 2(ii) 题：$R(A) \to C(A)$ 的线性同构 -/

private lemma rowSpace_coord_relation {v : Fin 4 → ℝ} (hv : v ∈ rowSpace matA) :
    2 * v 0 - v 1 - 3 * v 2 + 4 * v 3 = 0 := by
  rw [rowSpace] at hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  rw [← hc]
  simp [matA, Fin.sum_univ_three]
  ring

private lemma nullSpace_eq_smul {v : Fin 4 → ℝ} (hv : v ∈ nullSpace matA) :
    v = (v 3 / 4) • (![2, -1, -3, 4] : Fin 4 → ℝ) := by
  change Matrix.mulVecLin matA v = 0 at hv
  rw [Matrix.mulVecLin_apply] at hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2
  ext j
  fin_cases j <;> simp <;> linarith

private lemma mapRtoC_injective : Function.Injective (mapRtoC matA) := by
  intro x y hxy
  have hz : mapRtoC matA (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hwN : ((x - y : rowSpace matA) : Fin 4 → ℝ) ∈ nullSpace matA := by
    change Matrix.mulVecLin matA ((x - y : rowSpace matA) : Fin 4 → ℝ) = 0
    rw [Matrix.mulVecLin_apply]
    exact congrArg Subtype.val hz
  have hwR : ((x - y : rowSpace matA) : Fin 4 → ℝ) ∈ rowSpace matA :=
    (x - y : rowSpace matA).property
  have hcoord := rowSpace_coord_relation hwR
  have hsmul := nullSpace_eq_smul hwN
  rw [hsmul] at hcoord
  simp at hcoord
  have hs : ((x - y : rowSpace matA) : Fin 4 → ℝ) 3 / 4 = 0 := by
    simp only [Submodule.coe_sub, Pi.sub_apply]
    linarith
  have hzero : ((x - y : rowSpace matA) : Fin 4 → ℝ) = 0 := by
    rw [hsmul, hs, zero_smul]
  have hsub : x - y = 0 := Subtype.ext hzero
  exact sub_eq_zero.mp hsub

theorem p2_2 : p2_2_stmt := by
  rcases p2_1 with ⟨⟨_, _⟩, ⟨hRli, hRspan⟩, ⟨hCli, hCspan⟩⟩
  have hRrank : Module.finrank ℝ (rowSpace matA) = 3 := by
    rw [← hRspan]
    simpa using finrank_span_eq_card hRli
  have hCrank : Module.finrank ℝ (colSpace matA) = 3 := by
    rw [← hCspan]
    simpa using finrank_span_eq_card hCli
  have hdim : Module.finrank ℝ (rowSpace matA) = Module.finrank ℝ (colSpace matA) := by
    rw [hRrank, hCrank]
  refine ⟨(mapRtoC matA).linearEquivOfInjective mapRtoC_injective hdim, ?_⟩
  rfl

end

end awesome_exams.ma107.midterm.y2025_fall.p2
