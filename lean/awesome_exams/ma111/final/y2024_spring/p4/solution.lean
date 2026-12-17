module

public import awesome_exams.ma111.final.y2024_spring.p4.statement
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.final.y2024_spring.p4

open scoped ComplexInnerProductSpace

public section

/-!
# 2024 春 高等代数 II 期末 第 4 题：解答

- `p4_1`：对偶基展开公式。对 `v` 在基 `b` 下的坐标逐分量证明
  `b.repr v i = ⟪c i, v⟫`：先把右端按 `b` 展开，再用 `Dual b c` 把
  `⟪c i, b j⟫` 化为 `if i = j then 1 else 0`（内积对第一变量共轭线性，
  故取共轭后 `δ_{ij}` 不变），最后用 `b.sum_repr v` 还原。
- `p4_2`：对偶基存在性。取 `f j = (toDual ℂ E).symm (b.dualBasis j)`（把
  `Module.Dual` 通过有限维连续线性映射识别为 `StrongDual`，再经 Riesz 表示
  映回 `E`）；由 `⟪b i, f j⟫ = δ_{ij}` 得 `f` 线性无关，又 `card (Fin m) =
  finrank ℂ E`，故 `f` 是基；以此基 `c` 即满足 `Dual b c`。
- `p4_3`：由 `p4_1` 将 `c j` 按基 `b` 展开为 `∑ k, ⟪c k, c j⟫ • b k`，
  与 `b i` 作内积即得 `∑ k, ⟪b i, b k⟫ * ⟪c k, c j⟫ = ⟪b i, c j⟫ = δ_{ij}`，
  这正是 `Gram b * Gram c = 1` 的 `(i, j)` 元。
- `p4_4`：反例取 `E = EuclideanSpace ℂ (Fin 1)`，`b` 为标准正交基，
  `c = -b`。则 `Gram b = 1`、`Gram c = Gram b = 1`，故 `Gram b * Gram c = 1`；
  但 `⟪b 0, c 0⟫ = -1 ≠ 1`，故 `¬ Dual b c`。
-/

/-- 第 4-1 题：对偶基展开公式。 -/
theorem p4_1 : p4_1_stmt := by
  intro E _ _ _ m b c hbc v
  have hcoeff : ∀ i : Fin m, b.repr v i = ⟪c i, v⟫ := by
    intro i
    have hji : ∀ j : Fin m, ⟪c i, b j⟫ = if i = j then (1 : ℂ) else 0 := by
      intro j
      have h := congrArg (starRingEnd ℂ) (hbc j i)
      rw [inner_conj_symm (x := c i) (y := b j)] at h
      simpa [eq_comm] using h
    calc b.repr v i
        = ∑ j : Fin m, b.repr v j * (if i = j then (1 : ℂ) else 0) := by simp
      _ = ∑ j : Fin m, b.repr v j * ⟪c i, b j⟫ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hji j]
      _ = ∑ j : Fin m, ⟪c i, b.repr v j • b j⟫ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inner_smul_right]
      _ = ⟪c i, ∑ j : Fin m, b.repr v j • b j⟫ := by
          rw [inner_sum]
      _ = ⟪c i, v⟫ := by rw [b.sum_repr v]
  calc v = ∑ i : Fin m, b.repr v i • b i := (b.sum_repr v).symm
    _ = ∑ i : Fin m, ⟪c i, v⟫ • b i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcoeff i]

/-- 第 4-2 题：对偶基的存在性。 -/
theorem p4_2 : p4_2_stmt := by
  intro E _ _ _ m b
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let L : Module.Dual ℂ E ≃ₗ[ℂ] StrongDual ℂ E := LinearMap.toContinuousLinearMap
  let f : Fin m → E := fun j =>
    (InnerProductSpace.toDual ℂ E).symm (L (b.dualBasis j))
  have hinner : ∀ i j : Fin m, ⟪b i, f j⟫ = if i = j then (1 : ℂ) else 0 := by
    intro i j
    have h : ⟪f j, b i⟫ = if i = j then (1 : ℂ) else 0 := by
      have h1 : ⟪f j, b i⟫ = (L (b.dualBasis j)) (b i) := by
        simp [f]
      rw [h1]
      have h2 : (L (b.dualBasis j)) (b i) = (b.dualBasis j) (b i) := rfl
      rw [h2, b.dualBasis_apply_self]
    rw [← inner_conj_symm (x := b i) (y := f j), h]
    simp
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun x : E => ⟪b i, x⟫) hg
    simp only [inner_sum, inner_smul_right, inner_zero_right] at h
    calc g i = ∑ j : Fin m, g j * (if i = j then (1 : ℂ) else 0) := by simp
      _ = ∑ j : Fin m, g j * ⟪b i, f j⟫ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hinner i j]
      _ = 0 := h
  have hcard : Fintype.card (Fin m) = Module.finrank ℂ E := by
    simpa using (Module.finrank_eq_card_basis b).symm
  let c : Module.Basis (Fin m) ℂ E :=
    basisOfLinearIndependentOfCardEqFinrank' (K := ℂ) f hli hcard
  refine ⟨c, ?_⟩
  intro i j
  have hcj : c j = f j := by simp [c]
  rw [hcj]
  exact hinner i j

/-- 第 4-3 题：对偶基的 Gram 矩阵互为逆矩阵。 -/
theorem p4_3 : p4_3_stmt := by
  intro E _ _ _ m b c hbc
  have h := p4_1 E m b c hbc
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcj : c j = ∑ k : Fin m, ⟪c k, c j⟫ • b k := h (c j)
  have hinner : ⟪b i, c j⟫ = ∑ k : Fin m, ⟪c k, c j⟫ * ⟪b i, b k⟫ := by
    conv_lhs => rw [hcj]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right]
  rw [← hbc i j, hinner]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Gram]
  rw [mul_comm]

/-- 第 4-4 题：逆 Gram 矩阵未必推出对偶基的反例（一维，`c = -b`）。 -/
theorem p4_4 : p4_4_stmt := by
  let E := EuclideanSpace ℂ (Fin 1)
  let b : Module.Basis (Fin 1) ℂ E := (EuclideanSpace.basisFun (Fin 1) ℂ).toBasis
  let c : Module.Basis (Fin 1) ℂ E := b.map (LinearEquiv.neg ℂ)
  have hb_coe : ⇑b = ⇑(EuclideanSpace.basisFun (Fin 1) ℂ) := by
    simp [b]
  have horth : ∀ i j : Fin 1, ⟪b i, b j⟫ = if i = j then (1 : ℂ) else 0 := by
    intro i j
    have h := (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 1) ℂ).orthonormal) i j
    rw [hb_coe]
    exact h
  have hcpoint : ∀ i : Fin 1, c i = -b i := by
    intro i
    simp [c]
  have hb : Gram b = 1 := by
    ext i j
    rw [Matrix.one_apply, Gram]
    exact horth i j
  have hc : Gram c = 1 := by
    ext i j
    rw [Matrix.one_apply, Gram, hcpoint i, hcpoint j]
    simp only [inner_neg_left, inner_neg_right, neg_neg]
    exact horth i j
  refine ⟨E, inferInstance, inferInstance, inferInstance, b, c, ?_, ?_⟩
  · rw [hb, hc, Matrix.one_mul]
  · intro h
    have h00 : ⟪b 0, c 0⟫ = 1 := by simpa using h 0 0
    rw [hcpoint 0, inner_neg_right, horth (0 : Fin 1) (0 : Fin 1)] at h00
    norm_num at h00

/-- 第 4 题整题：`p4_1 ∧ p4_2 ∧ p4_3 ∧ p4_4`。 -/
theorem p4 : p4_stmt := ⟨p4_1, p4_2, p4_3, p4_4⟩

end

end awesome_exams.ma111.final.y2024_spring.p4
