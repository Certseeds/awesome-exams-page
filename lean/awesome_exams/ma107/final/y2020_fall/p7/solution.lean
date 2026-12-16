module

public import awesome_exams.ma107.final.y2020_fall.p7.statement
import Mathlib.RingTheory.SimpleRing.Principal

set_option linter.style.header false

/-!
# 2020 秋 高等代数 I 期末 第 7 题：解答

设 `K` 是特征不为 `2` 的域，`A` 是 `K` 上的 `n` 阶方阵，`X` 是 `K^n` 中的列向量。

- `p7_1`：`A` 反对称 `↔` 对任意列向量 `X` 有 `XᵀAX = 0`。正向用 `(XᵀAX)ᵀ = XᵀAᵀX` 与
  `2 ≠ 0`；反向取 `X = e_i`、`X = e_i + e_j`，得 `Aᵢᵢ = 0`、`Aᵢⱼ + Aⱼᵢ = 0`。
- `p7_2`：`A` 对称且对任意 `X` 有 `XᵀAX = 0` 时，由 `p7_1` 得 `Aᵀ = -A`，结合 `Aᵀ = A`
  得 `2A = 0`，故 `A = 0`。
- `p7_3`：取 `B = 2⁻¹(A + Aᵀ)`、`C = 2⁻¹(A - Aᵀ)`，则 `B` 对称、`C` 反对称且 `B + C = A`。
-/

namespace awesome_exams.ma107.final.y2020_fall.p7

open scoped Matrix

public section

/-- 第 7-1 题：`A` 反对称当且仅当对任意列向量 `X` 有 `XᵀAX = 0`。

（⇒）由 `(XᵀAX)ᵀ = XᵀAᵀX = -XᵀAX` 得 `2·XᵀAX = 0`，由 `2 ≠ 0` 得 `XᵀAX = 0`；
（⇐）取 `X = e_i` 得 `Aᵢᵢ = 0`，取 `X = e_i + e_j` 得 `Aᵢⱼ + Aⱼᵢ = 0`，故 `Aᵀ = -A`。 -/
theorem p7_1 : p7_1_stmt := by
  intro K _ _ n A
  constructor
  · intro hA X
    have h1 : X ⬝ᵥ (A *ᵥ X) = X ⬝ᵥ (Aᵀ *ᵥ X) := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
    have h2 : X ⬝ᵥ (Aᵀ *ᵥ X) = -(X ⬝ᵥ (A *ᵥ X)) := by
      rw [hA, Matrix.neg_mulVec, dotProduct_neg]
    have h3 : X ⬝ᵥ (A *ᵥ X) = -(X ⬝ᵥ (A *ᵥ X)) := by
      calc X ⬝ᵥ (A *ᵥ X) = X ⬝ᵥ (Aᵀ *ᵥ X) := h1
        _ = -(X ⬝ᵥ (A *ᵥ X)) := h2
    have h4 : X ⬝ᵥ (A *ᵥ X) + X ⬝ᵥ (A *ᵥ X) = 0 := (eq_neg_iff_add_eq_zero).mp h3
    have h5 : (2 : K) * (X ⬝ᵥ (A *ᵥ X)) = 0 := by
      rw [two_mul]
      exact h4
    exact (mul_eq_zero.mp h5).resolve_left two_ne_zero
  · intro hq
    rw [IsSkewSymm]
    ext i j
    have hii : A i i = 0 := by
      have h := hq (Pi.single i 1)
      rw [Matrix.mulVec_single_one, single_dotProduct] at h
      simpa using h
    have hjj : A j j = 0 := by
      have h := hq (Pi.single j 1)
      rw [Matrix.mulVec_single_one, single_dotProduct] at h
      simpa using h
    have hij : A i i + A i j + (A j i + A j j) = 0 := by
      have h := hq (Pi.single i 1 + Pi.single j 1)
      rw [Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
        add_dotProduct, dotProduct_add, dotProduct_add,
        single_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct] at h
      simpa using h
    have hsum : A i j + A j i = 0 := by
      rw [hii, hjj] at hij
      simpa using hij
    simp only [Matrix.transpose_apply]
    exact eq_neg_of_add_eq_zero_right hsum

/-- 第 7-2 题：`A` 对称且对任意 `X` 有 `XᵀAX = 0`，则 `A = 0`。

由 `p7_1` 得 `Aᵀ = -A`；又 `Aᵀ = A`，故 `A = -A`，即 `2A = 0`；由 `2 ≠ 0` 得 `A = 0`。 -/
theorem p7_2 : p7_2_stmt := by
  intro K _ _ n A hsym hq
  have hskew : IsSkewSymm A := (p7_1 A).mpr hq
  have hA : A = -A := hsym.eq.symm.trans hskew
  ext i j
  have h1 : A i j = -A i j := by
    have := congrFun (congrFun hA i) j
    simpa using this
  have h2 : A i j + A i j = 0 := by
    rw [eq_neg_iff_add_eq_zero] at h1
    exact h1
  have h3 : (2 : K) * A i j = 0 := by
    rw [two_mul]
    exact h2
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

/-- 第 7-3 题：任意方阵 `A` 可分解为对称阵与反对称阵之和。

取对称部分 `B = 2⁻¹(A + Aᵀ)` 与反对称部分 `C = 2⁻¹(A - Aᵀ)`。 -/
theorem p7_3 : p7_3_stmt := by
  intro K _ _ n A
  refine ⟨(2 : K)⁻¹ • (A + Aᵀ), (2 : K)⁻¹ • (A - Aᵀ), ?_, ?_, ?_⟩
  · change ((2 : K)⁻¹ • (A + Aᵀ))ᵀ = (2 : K)⁻¹ • (A + Aᵀ)
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  · change ((2 : K)⁻¹ • (A - Aᵀ))ᵀ = -((2 : K)⁻¹ • (A - Aᵀ))
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose]
    simp [smul_sub]
  · rw [← smul_add]
    have h2 : (A + Aᵀ) + (A - Aᵀ) = (2 : K) • A := by
      rw [two_smul]
      abel
    rw [h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

end

end awesome_exams.ma107.final.y2020_fall.p7
