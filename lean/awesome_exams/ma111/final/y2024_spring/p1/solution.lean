module

public import awesome_exams.ma111.final.y2024_spring.p1.statement
import Mathlib.Analysis.Matrix.Order

set_option linter.style.header false
set_option linter.dupNamespace false

open scoped MatrixOrder Matrix

namespace awesome_exams.ma111.final.y2024_spring.p1

public section

/-- 第 1(1) 题：`≥` 是 `X n` 上的偏序：自反、反对称、传递。 -/
theorem p1_1 : p1_1_stmt := by
  intro n A B C
  refine ⟨?_, ?_, ?_⟩
  · -- 自反性：`A - A = 0` 半正定
    change (A.1 - A.1).PosSemidef
    rw [sub_self]
    exact Matrix.PosSemidef.zero
  · -- 反对称性：`A - B` 与 `B - A` 均半正定，由矩阵偏序的反对称性得 `A = B`
    intro hAB hBA
    have h1 : B.1 ≤ A.1 := Matrix.le_iff.mpr hAB
    have h2 : A.1 ≤ B.1 := Matrix.le_iff.mpr hBA
    exact Subtype.ext (le_antisymm h2 h1)
  · -- 传递性：半正定矩阵之和仍半正定
    intro hAB hBC
    change (A.1 - C.1).PosSemidef
    have hAB' : (A.1 - B.1).PosSemidef := hAB
    have hBC' : (B.1 - C.1).PosSemidef := hBC
    have h := hAB'.add hBC'
    have heq : (A.1 - B.1) + (B.1 - C.1) = A.1 - C.1 := by abel
    rw [← heq]
    exact h

/-- 第 1(2) 题：`Y` 是凸集：半正定矩阵的非负系数凸组合仍半正定。 -/
theorem p1_2 : p1_2_stmt := by
  intro n t A B ht0 ht1 hA hB
  change (t • A.1 + (1 - t) • B.1).PosSemidef
  have hA' : A.1.PosSemidef := hA
  have hB' : B.1.PosSemidef := hB
  exact (hA'.smul ht0).add (hB'.smul (sub_nonneg.mpr ht1))

/-- 第 1(3) 题：两个交换的半正定矩阵之积仍半正定（C⋆-代数中交换非负元之积非负）。 -/
theorem p1_3 : p1_3_stmt := by
  intro n A B hA hB hcomm
  change (A.1 * B.1).PosSemidef
  have hA' : A.1.PosSemidef := hA
  have hB' : B.1.PosSemidef := hB
  have ha : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ A.1 := Matrix.nonneg_iff_posSemidef.mpr hA'
  have hb : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ B.1 := Matrix.nonneg_iff_posSemidef.mpr hB'
  have hc : Commute A.1 B.1 := hcomm
  exact Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg ha hb hc)

/-- 第 1(4) 题：`tr(A B) ≥ 0` 对所有半正定 `B` 成立当且仅当 `A` 半正定。 -/
theorem p1_4 : p1_4_stmt := by
  intro n A
  constructor
  · -- `(→)`：取 `B = x (star x)ᵀ`，把 `tr(A B)` 化为 `star x ⬝ᵥ (A *ᵥ x)`
    intro h
    have hAherm : A.1.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr A.2
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hAherm, fun x => ?_⟩
    have hB : (Matrix.vecMulVec x (star x)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
    have hnonneg : 0 ≤ (A.1 * Matrix.vecMulVec x (star x)).trace := h _ hB
    have htr : (A.1 * Matrix.vecMulVec x (star x)).trace = star x ⬝ᵥ (A.1 *ᵥ x) := by
      rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
    rw [← htr]
    exact hnonneg
  · -- `(←)`：`A = (√A)²`，`tr(A B) = tr(Sᴴ B S) ≥ 0`（`S = √A` 半正定）
    intro hA B hB
    have hA' : A.1.PosSemidef := hA
    have hB' : B.PosSemidef := hB
    have hAn : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ A.1 := Matrix.nonneg_iff_posSemidef.mpr hA'
    have hSsq : (CFC.sqrt A.1) ^ 2 = A.1 := CFC.sq_sqrt A.1 hAn
    have hSpos : (CFC.sqrt A.1).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A.1)
    have hSH : (CFC.sqrt A.1)ᴴ = CFC.sqrt A.1 := hSpos.isHermitian
    have hconj : ((CFC.sqrt A.1)ᴴ * B * CFC.sqrt A.1).PosSemidef :=
      hB'.conjTranspose_mul_mul_same (CFC.sqrt A.1)
    have htr : ((CFC.sqrt A.1)ᴴ * B * CFC.sqrt A.1).trace = (A.1 * B).trace := by
      rw [hSH, Matrix.trace_mul_cycle, ← sq, hSsq]
    rw [← htr]
    exact hconj.trace_nonneg

/-- 第 1 题：四个小问的合取。 -/
theorem p1 : p1_stmt := ⟨p1_1, p1_2, p1_3, p1_4⟩

end

end awesome_exams.ma111.final.y2024_spring.p1
