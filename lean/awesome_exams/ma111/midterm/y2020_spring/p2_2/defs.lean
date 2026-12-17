module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_2

open Polynomial

@[expose] public section

/-- 第 2 题 (2-2) 中的多项式空间 $V = K[X]_{\le n}$：
域 $K$ 上次数不超过 $n$ 的多项式全体构成的 $K$-向量空间，
即 Mathlib 的 `Polynomial.degreeLE K n`。 -/
noncomputable abbrev V (K : Type*) [Field K] (n : ℕ) : Submodule K K[X] :=
  Polynomial.degreeLE K n

/-- 第 2 题 (2-2) 中的线性变换 $A : V \to V$，
$P(X) \longmapsto P''(X) X$（$P''$ 表示多项式 $P$ 的二阶导数），
即 $P \mapsto X \cdot P''$。这里先验证 $X \cdot P''$ 仍属于 $V$
（次数不超过 $n$），再给出 $V$ 到自身的 $K$-线性映射。 -/
noncomputable def A (K : Type*) [Field K] (n : ℕ) : V K n →ₗ[K] V K n where
  toFun P := ⟨X * derivative (derivative (P : K[X])), by
    change (X * derivative (derivative (P : K[X]))) ∈ Polynomial.degreeLE K (n : WithBot ℕ)
    rw [Polynomial.mem_degreeLE]
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    have hm' : n < m := WithBot.coe_lt_coe.mp hm
    have hP : ∀ j : ℕ, n < j → (P : K[X]).coeff j = 0 := fun j hj =>
      (Polynomial.degree_le_iff_coeff_zero (P : K[X]) (n : WithBot ℕ)).mp
        (Polynomial.mem_degreeLE.mp P.2) j (WithBot.coe_lt_coe.mpr hj)
    cases m with
    | zero => exact Polynomial.coeff_X_mul_zero _
    | succ j =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
        rw [hP (j + 2) (by omega)]
        simp⟩
  map_add' P Q := by
    apply Subtype.ext
    simp [mul_add]
  map_smul' c P := by
    apply Subtype.ext
    simp

end

end awesome_exams.ma111.midterm.y2020_spring.p2_2
