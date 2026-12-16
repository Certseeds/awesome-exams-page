module

public import awesome_exams.ma107.final.y2020_fall.p2.statement
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Lemma

set_option linter.style.header false

/-!
# 2020 秋 高等代数 I 期末 第 2-3 题：解答

设 `A` 为 `3 × 5` 实矩阵，`R(A)` 为行空间，`C(A)` 为列空间。证明映射 `T : X ↦ A X`
是 `R(A) → C(A)` 的满线性映射。

要点：
- `R(A) = range (Aᵀ).mulVecLin`；
- 在实数域上 `R(A) ∩ ker A = {0}`：若 `x = Aᵀ z` 且 `A x = 0`，则
  `xᵀ x = (Aᵀ z)ᵀ x = zᵀ (A x) = 0`，而 `xᵀ x = ∑ xᵢ² = 0` 推出 `x = 0`；
- 由秩-零化度定理，`dim R(A) + dim ker A = 5`，结合 `dim R(A) = dim C(A)` 得
  `R(A) ⊔ ker A = ⊤`，故任意 `x` 可写成 `r + k`（`r ∈ R(A)`，`k ∈ ker A`），于是
  `A x = A r`，说明 `T` 满射。

（本证明依赖 `ℝ` 是实域：`xᵀ x = ∑ xᵢ² = 0 ⇒ x = 0`；在复矩阵或一般域上结论不成立。）
-/

namespace awesome_exams.ma107.final.y2020_fall.p2

open scoped Matrix

public section

/-- 行空间等于 `Aᵀ` 的像（列空间之转置）。 -/
private lemma rowSpace_eq_range (A : Matrix (Fin 3) (Fin 5) ℝ) :
    rowSpace A = LinearMap.range (Matrix.transpose A).mulVecLin := by
  apply le_antisymm
  · rw [rowSpace, Submodule.span_le]
    rintro v ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp
  · rintro v ⟨z, rfl⟩
    change (Matrix.transpose A) *ᵥ z ∈ rowSpace A
    have hsum : (Matrix.transpose A) *ᵥ z = ∑ i, z i • A.row i := by
      ext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- 在实数域上，行空间与零空间交为 `{0}`。 -/
private lemma rowSpace_inf_ker (A : Matrix (Fin 3) (Fin 5) ℝ) :
    rowSpace A ⊓ LinearMap.ker A.mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hxrow, hxker⟩
  have hxker' : A *ᵥ x = 0 := by simpa [LinearMap.mem_ker] using hxker
  rw [rowSpace_eq_range] at hxrow
  obtain ⟨z, hz⟩ := hxrow
  have hz' : (Matrix.transpose A) *ᵥ z = x := by
    simpa only [Matrix.mulVecLin_apply] using hz
  have hxx : x ⬝ᵥ x = 0 := by
    have h := Matrix.dotProduct_transpose_mulVec A x z
    rw [hz', hxker'] at h
    simpa using h
  have hsum : ∑ i, x i * x i = 0 := by simpa [dotProduct] using hxx
  have hzero : ∀ i, x i = 0 := by
    have h := (Finset.sum_mul_self_eq_zero_iff (Finset.univ) x).mp (by simpa using hsum)
    simpa using h
  funext i
  exact hzero i

/-- `R(A) + ker A = ℝ⁵`：由秩-零化度定理与 `dim R(A) = dim C(A)` 得到。 -/
private lemma rowSpace_sup_ker (A : Matrix (Fin 3) (Fin 5) ℝ) :
    rowSpace A ⊔ LinearMap.ker A.mulVecLin = ⊤ := by
  have hfr : Module.finrank ℝ (rowSpace A) = Module.finrank ℝ (colSpace A) := by
    have h1 : Module.finrank ℝ (rowSpace A) = A.rank := by
      rw [rowSpace]
      exact (Matrix.rank_eq_finrank_span_row A).symm
    have h2 : Module.finrank ℝ (colSpace A) = A.rank := by
      rw [colSpace, Matrix.range_mulVecLin]
      exact (Matrix.rank_eq_finrank_span_cols A).symm
    rw [h1, h2]
  have hinf := rowSpace_inf_ker A
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace A) (LinearMap.ker A.mulVecLin)
  rw [hinf] at h1
  simp at h1
  have h5 : Module.finrank ℝ (Fin 5 → ℝ) = 5 := Module.finrank_fin_fun ℝ
  have hrn : Module.finrank ℝ (colSpace A) + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 5 := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [h5] at h
    change Module.finrank ℝ (colSpace A) + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 5 at h
    exact h
  apply Submodule.eq_top_of_finrank_eq
  rw [h5]
  omega

/-- 第 2-3 题：`T : X ↦ A X` 是 `R(A) → C(A)` 的满线性映射。 -/
theorem p2_3 : p2_3_stmt := by
  intro A
  let T : rowSpace A →ₗ[ℝ] colSpace A :=
    { toFun := Tfun A
      map_add' := fun x y => by
        apply Subtype.ext
        simp [Tfun, Matrix.mulVec_add]
      map_smul' := fun c x => by
        apply Subtype.ext
        simp [Tfun, Matrix.mulVec_smul] }
  refine ⟨T, ?_, ?_⟩
  · intro x
    simp [T]
  · intro y
    obtain ⟨x, hx⟩ := y.2
    have hx' : A *ᵥ x = y.1 := by simpa using hx
    have hxmem : x ∈ rowSpace A ⊔ LinearMap.ker A.mulVecLin := by
      rw [rowSpace_sup_ker A]
      exact Submodule.mem_top
    obtain ⟨r, hr, k, hk, hxk⟩ := (Submodule.mem_sup.mp hxmem)
    have hk' : A *ᵥ k = 0 := by simpa [LinearMap.mem_ker] using hk
    have hxr : A *ᵥ r = y.1 := by
      have h := hx'
      rw [← hxk] at h
      rwa [Matrix.mulVec_add, hk', add_zero] at h
    refine ⟨⟨r, hr⟩, ?_⟩
    apply Subtype.ext
    have hT : (T ⟨r, hr⟩ : Fin 3 → ℝ) = A *ᵥ r := by simp [T, Tfun]
    rw [hT, hxr]

end

end awesome_exams.ma107.final.y2020_fall.p2
