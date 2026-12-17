module

public import awesome_exams.ma111.midterm.y2022_spring.p2_c.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open Module

namespace awesome_exams.ma111.midterm.y2022_spring.p2_c

public section

/-!
# 2022 春 高等代数 II 期中 第 2-C 题：解答

记 `G = gram n = n I - J`（`J` 为全 `1` 矩阵）。对任意 `x : Fin n → ℝ`，

`(G *ᵥ x) i = (n : ℝ) * x i - ∑ j, x j`，

故 `G *ᵥ x = 0` 等价于对每个 `i` 有 `(n : ℝ) * x i = ∑ j, x j`。当 `n > 0` 时
`(n : ℝ) ≠ 0`，于是所有分量 `x i` 相等，`ker G = span {(1, …, 1)}`。全 `1` 向量非零，
故 `finrank ℝ (ker G) = 1`。由秩-零化度定理
`finrank ℝ (range G) + finrank ℝ (ker G) = finrank ℝ (Fin n → ℝ) = n`，得
`rank G = finrank ℝ (range G) = n - 1`。
-/

/-- 计算 `gram n *ᵥ x` 的第 `i` 个分量：`(n : ℝ) * x i - ∑ j, x j`。 -/
private lemma gram_mulVec_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    (Matrix.mulVec (gram n) x) i = (n : ℝ) * x i - ∑ j : Fin n, x j := by
  rw [Matrix.mulVec_apply_eq_sum]
  have hterm : ∀ j : Fin n, gram n i j * x j = (if i = j then (n : ℝ) * x j else 0) - x j := by
    intro j
    have hval : gram n i j = (if i = j then (n : ℝ) else 0) - 1 := by
      unfold gram
      split_ifs <;> ring
    rw [hval, sub_mul, ite_mul, zero_mul]
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq]
  simp

/-- 全 `1` 向量属于 `gram n` 的核。 -/
private lemma gram_mulVec_oneVec (n : ℕ) :
    Matrix.mulVec (gram n) (fun _ : Fin n => (1 : ℝ)) = 0 := by
  funext i
  rw [gram_mulVec_apply]
  simp [Finset.sum_const, Fintype.card_fin]

/-- 当 `n > 0` 时，`gram n` 的核恰为全 `1` 向量张成的一维子空间。 -/
private lemma ker_eq_span_one (n : ℕ) (hn : 0 < n) :
    LinearMap.ker ((gram n).mulVecLin) = Submodule.span ℝ {fun _ : Fin n => (1 : ℝ)} := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hcomp : ∀ i : Fin n, (n : ℝ) * x i = ∑ j : Fin n, x j := by
      intro i
      have h := congrFun hx i
      rw [gram_mulVec_apply] at h
      exact sub_eq_zero.mp h
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
    have heq : ∀ i : Fin n, x i = x ⟨0, hn⟩ := by
      intro i
      apply mul_left_cancel₀ hnne
      rw [hcomp i, hcomp ⟨0, hn⟩]
    rw [Submodule.mem_span_singleton]
    refine ⟨x ⟨0, hn⟩, ?_⟩
    ext i
    simp [heq i]
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (LinearMap.mem_ker.mpr (by rw [Matrix.mulVecLin_apply]; exact gram_mulVec_oneVec n)))

/-- `gram n` 是对称矩阵。 -/
private lemma gram_isSymm (n : ℕ) : (gram n).IsSymm := by
  ext i j
  simp [gram, eq_comm]

/-- `gram n` 表示二次型 `quadForm n`：`xᵀ (gram n) x = quadForm n x`。 -/
private lemma dotProduct_gram_mulVec (n : ℕ) (x : Fin n → ℝ) :
    dotProduct x ((gram n).mulVec x) = quadForm n x := by
  rw [dotProduct, quadForm]
  have hterm : ∀ i : Fin n,
      x i * (Matrix.mulVec (gram n) x) i = (n : ℝ) * (x i) ^ 2 - x i * ∑ j : Fin n, x j := by
    intro i
    rw [gram_mulVec_apply]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, sq]

theorem p2_c : p2_c_stmt := by
  intro n hn
  refine ⟨gram_isSymm n, dotProduct_gram_mulVec n, ?_⟩
  rw [Matrix.rank]
  have hker : LinearMap.ker ((gram n).mulVecLin) = Submodule.span ℝ {fun _ : Fin n => (1 : ℝ)} :=
    ker_eq_span_one n hn
  have hone : (fun _ : Fin n => (1 : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    simp at h0
  have hkerdim : finrank ℝ (LinearMap.ker ((gram n).mulVecLin)) = 1 := by
    rw [hker]
    simpa using finrank_span_singleton (K := ℝ) (V := Fin n → ℝ) hone
  have hrank := LinearMap.finrank_range_add_finrank_ker ((gram n).mulVecLin)
  rw [hkerdim, Module.finrank_fin_fun] at hrank
  omega

end

end awesome_exams.ma111.midterm.y2022_spring.p2_c
