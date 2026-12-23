module

public import awesome_exams.ma111.midterm.y2024_spring.p8.statement

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2024_spring.p8

public section

/-!
# 2024 春 高等代数 II 期中 第 8 题：解答

8-1 取坐标向量组
$$f_0 = e_0 - e_1,\quad f_1 = e_1 - e_2,\quad f_2 = e_2 - e_3,\quad
f_3 = e_3 - e_4,\quad f_4 = e_0 + e_4,$$
其坐标矩阵行列式为 $2$，故当 $(2 : K) \ne 0$ 时为一组基；直接展开
$\langle f_i, f_j \rangle$ 得 $i \ne j$ 时为 $0$。

8-2 取坐标向量组
$$g_0 = e_0,\quad g_1 = e_1,\quad w_0 = e_0 - 2e_1 + e_2,\quad
w_1 = e_1 - 2e_2 + e_3,\quad w_2 = e_2 - 2e_3 + e_4,$$
其坐标矩阵行列式为 $1$，对任意域都是基；直接展开
$\langle b_i, b_j \rangle$ 恰为 `blockAlt`。
-/

/-- 8-1 的向量组线性无关：坐标方程给出
$c_0 + c_4 = 0$、$-c_0 + c_1 = 0$、$-c_1 + c_2 = 0$、$-c_2 + c_3 = 0$、
$-c_3 + c_4 = 0$，线性组合得 $2 c_0 = 0$，由 $2 \ne 0$ 得 $c_0 = 0$，
再依次得 $c_1 = c_2 = c_3 = c_4 = 0$。 -/
private lemma explicitBasisSym_linearIndependent.{u} (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) :
    LinearIndependent K (explicitBasisSym K) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2' := congrFun hc 2
  have h3 := congrFun hc 3
  have h4 := congrFun hc 4
  simp only [explicitBasisSym, Fin.isValue, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, smul_eq_mul, Fin.sum_univ_five,
    mul_one, Matrix.cons_val_one, mul_zero, add_zero, Matrix.cons_val,
    Pi.zero_apply, mul_neg, zero_add] at h0 h1 h2' h3 h4
  have hc0 : c 0 = 0 := by
    have h2c0 : (2 : K) * c 0 = 0 := by
      linear_combination h0 - h1 - h2' - h3 - h4
    exact (mul_eq_zero.mp h2c0).resolve_left h2
  have hc1 : c 1 = 0 := by linear_combination h1 + hc0
  have hc2 : c 2 = 0 := by linear_combination h2' + hc1
  have hc3 : c 3 = 0 := by linear_combination h3 + hc2
  have hc4 : c 4 = 0 := by linear_combination h4 + hc3
  intro i
  fin_cases i <;> assumption

/-- 8-2 的向量组线性无关：坐标方程给出
$c_0 + c_2 = 0$、$c_1 - 2c_2 + c_3 = 0$、$c_2 - 2c_3 + c_4 = 0$、
$c_3 - 2c_4 = 0$、$c_4 = 0$，自 $c_4$ 起逐次回代得所有系数为 $0$
（不需要 $2$ 可逆）。 -/
private lemma explicitBasisAlt_linearIndependent.{u} (K : Type u) [Field K] :
    LinearIndependent K (explicitBasisAlt K) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2' := congrFun hc 2
  have h3 := congrFun hc 3
  have h4 := congrFun hc 4
  simp only [explicitBasisAlt, Fin.isValue, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, smul_eq_mul, Fin.sum_univ_five,
    mul_one, Matrix.cons_val_one, mul_zero, add_zero, Matrix.cons_val,
    Pi.zero_apply, zero_add, mul_neg] at h0 h1 h2' h3 h4
  have hc4 : c 4 = 0 := by linear_combination h4
  have hc3 : c 3 = 0 := by linear_combination h3 + 2 * hc4
  have hc2 : c 2 = 0 := by linear_combination h2' + 2 * hc3 - hc4
  have hc1 : c 1 = 0 := by linear_combination h1 + 2 * hc2 - hc3
  have hc0 : c 0 = 0 := by linear_combination h0 - hc2
  intro i
  fin_cases i <;> assumption

/-- 8-1：当 $2 \ne 0$ 时，显式向量组 `explicitBasisSym K` 的坐标行列式为 $2$，
由线性无关与维数相等得到一组基；其 Gram 矩阵为对角矩阵，
即 $\langle f_i, f_j \rangle = 0$ 对 $i \ne j$。 -/
theorem p8_1.{u} : p8_1_stmt.{u} := by
  intro K _ h2
  have hli : LinearIndependent K (explicitBasisSym K) :=
    explicitBasisSym_linearIndependent K h2
  have hcard : Fintype.card (Fin 5) = Module.finrank K (Fin 5 → K) := by simp
  let b : Module.Basis (Fin 5) K (Fin 5 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ∀ i : Fin 5, b i = explicitBasisSym K i := by
    intro i
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨⟨b, hb⟩, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [bilSym, gSym, explicitBasisSym, Fin.sum_univ_five] at hij ⊢ <;> ring

/-- 8-2：显式向量组 `explicitBasisAlt K` 的坐标行列式为 $1$，对任意域都是一组基；
其 Gram 矩阵逐项等于 `blockAlt K`，即一个 $2 \times 2$ 交错块与
三个 $1 \times 1$ 零块的分块对角矩阵。 -/
theorem p8_2.{u} : p8_2_stmt.{u} := by
  intro K _ _
  have hli : LinearIndependent K (explicitBasisAlt K) :=
    explicitBasisAlt_linearIndependent K
  have hcard : Fintype.card (Fin 5) = Module.finrank K (Fin 5 → K) := by simp
  let b : Module.Basis (Fin 5) K (Fin 5 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ∀ i : Fin 5, b i = explicitBasisAlt K i := by
    intro i
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨⟨b, hb⟩, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [bilAlt, gAlt, blockAlt, explicitBasisAlt, Fin.sum_univ_five] <;> ring

/-- 第 8 题整题：8-1 与 8-2 的合取。 -/
theorem p8.{u} : p8_stmt.{u} := ⟨p8_1, p8_2⟩

end

end awesome_exams.ma111.midterm.y2024_spring.p8
