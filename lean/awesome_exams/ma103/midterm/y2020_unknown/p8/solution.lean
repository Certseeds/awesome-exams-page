module

public import awesome_exams.ma103.midterm.y2020_unknown.p8.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p8

open scoped Matrix

public section

/-- 秩为 2 的 `3 × 3` 矩阵其左乘线性映射的零空间维数为 1。 -/
private lemma finrank_ker_mulVecLin (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : rankTwoCubeZero A) :
    Module.finrank ℝ (Matrix.mulVecLin A).ker = 1 := by
  have h := (Matrix.mulVecLin A).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h
  have hr : Module.finrank ℝ (Matrix.mulVecLin A).range = 2 := hA.1
  simp only [Fintype.card_fin] at h
  omega

/-- 由 `A ^ 3 = 0` 得 `A²` 的像空间包含于 `A` 的核空间。 -/
private lemma range_sq_le_ker (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : rankTwoCubeZero A) :
    LinearMap.range (Matrix.mulVecLin (A ^ 2)) ≤ LinearMap.ker (Matrix.mulVecLin A) := by
  intro w hw
  obtain ⟨x, rfl⟩ := hw
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec]
  have h3 : A * A ^ 2 = 0 := by
    rw [← pow_succ']
    exact hA.2
  rw [h3, Matrix.zero_mulVec]

set_option linter.dupNamespace false in
/-- 8-(A)：若 `rank A = 2` 且 `A ^ 3 = 0`，则 `rank (A ^ 2) = 1`。 -/
theorem p8_1 : p8_1_stmt := by
  intro A hA
  apply Nat.le_antisymm
  · exact (Submodule.finrank_mono (range_sq_le_ker A hA)).trans_eq
      (finrank_ker_mulVecLin A hA)
  · have hsyl := Matrix.rank_mul_ge A A
    rw [← pow_two, hA.1, Fintype.card_fin] at hsyl
    omega

/-- `ker A` 与 `range (A²)` 维数均为 1 且后者含于前者，故 `ker A ⊆ range (A²)`。 -/
private lemma mem_range_sq_of_mem_ker (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : rankTwoCubeZero A)
    (a1 : Fin 3 → ℝ) (ha1 : A *ᵥ a1 = 0) :
    a1 ∈ LinearMap.range (Matrix.mulVecLin (A ^ 2)) := by
  have hle := range_sq_le_ker A hA
  have hker : a1 ∈ LinearMap.ker (Matrix.mulVecLin A) := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact ha1
  have hfinK := finrank_ker_mulVecLin A hA
  have hfinS : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (A ^ 2))) = 1 := p8_1 A hA
  have heq : LinearMap.range (Matrix.mulVecLin (A ^ 2)) =
      LinearMap.ker (Matrix.mulVecLin A) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  exact heq ▸ hker

set_option linter.dupNamespace false in
/-- 8-(B)：存在 `a2, a3` 使得 `A a2 = a1` 且 `A ^ 2 a3 = a1`。 -/
theorem p8_2 : p8_2_stmt := by
  intro A hA a1 _ ha1
  have ha3 : a1 ∈ LinearMap.range (Matrix.mulVecLin (A ^ 2)) :=
    mem_range_sq_of_mem_ker A hA a1 ha1
  obtain ⟨x, hx⟩ := ha3
  rw [Matrix.mulVecLin_apply] at hx
  refine ⟨A *ᵥ x, x, ?_, hx⟩
  rw [Matrix.mulVec_mulVec, ← pow_two]
  exact hx

set_option linter.dupNamespace false in
/-- 8-(C)：满足条件的向量族 `![a1, a2, a3]` 在 `ℝ` 上线性无关。 -/
theorem p8_3 : p8_3_stmt := by
  intro A _ a1 a2 a3 hne ha1 ha2 ha3
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  change g 0 • a1 + g 1 • a2 + g 2 • a3 = 0 at hg
  have ha1sq : (A ^ 2) *ᵥ a1 = 0 := by
    rw [pow_two, ← Matrix.mulVec_mulVec, ha1, Matrix.mulVec_zero]
  have ha2sq : (A ^ 2) *ᵥ a2 = 0 := by
    rw [pow_two, ← Matrix.mulVec_mulVec, ha2, ha1]
  have h2 := congrArg (fun v => (A ^ 2) *ᵥ v) hg
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, ha1sq, ha2sq, ha3,
    smul_zero, add_zero, zero_add] at h2
  have hg2 : g 2 = 0 := (smul_eq_zero.mp h2).resolve_right hne
  simp only [hg2, zero_smul, add_zero] at hg
  have h1 := congrArg (fun v => A *ᵥ v) hg
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, ha1, ha2,
    smul_zero, zero_add] at h1
  have hg1 : g 1 = 0 := (smul_eq_zero.mp h1).resolve_right hne
  simp only [hg1, zero_smul, add_zero] at hg
  have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hne
  intro i
  fin_cases i <;> assumption

set_option linter.dupNamespace false in
/-- 第八大题总命题。 -/
theorem p8 : p8_stmt :=
  ⟨p8_1, p8_2, p8_3⟩

end

end awesome_exams.ma103.midterm.y2020_unknown.p8
