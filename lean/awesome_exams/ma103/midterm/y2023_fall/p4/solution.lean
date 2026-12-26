module

public import awesome_exams.ma103.midterm.y2023_fall.p4.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2023_fall.p4

@[expose] public section

private theorem mul_Xunique (a : ℝ) (ha2 : a ≠ -2) :
    matA a * Xunique a = matB a := by
  have h2 : a + 2 ≠ 0 := by
    intro h
    apply ha2
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, matA, matB, Xunique, Fin.sum_univ_three] <;>
    field_simp [h2] <;> ring

theorem p4_1 : p4_1_stmt := by
  intro a
  constructor
  · rintro ⟨X, hX⟩ ha
    subst ha
    have h0 := congrFun (congrFun hX 0) 1
    have h1 := congrFun (congrFun hX 1) 1
    have h2 := congrFun (congrFun hX 2) 1
    simp [Matrix.mul_apply, matA, matB, Fin.sum_univ_three] at h0 h1 h2
    linarith
  · intro ha
    by_cases ha1 : a = 1
    · subst ha1
      exact ⟨!![1, 1; -1, -1; 0, 0], by
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.mul_apply, matA, matB, Fin.sum_univ_three]⟩
    · exact ⟨Xunique a, mul_Xunique a ha⟩

theorem p4_2 : p4_2_stmt := by
  intro a ha1 ha2
  refine ⟨mul_Xunique a ha2, ?_⟩
  intro X hX
  have hU := mul_Xunique a ha2
  have hne : (a - 1) * (a + 2) ≠ 0 := by
    apply mul_ne_zero
    · intro h
      apply ha1
      linarith
    · intro h
      apply ha2
      linarith
  ext i j
  have hx0 := congrFun (congrFun hX 0) j
  have hx1 := congrFun (congrFun hX 1) j
  have hx2 := congrFun (congrFun hX 2) j
  have hu0 := congrFun (congrFun hU 0) j
  have hu1 := congrFun (congrFun hU 1) j
  have hu2 := congrFun (congrFun hU 2) j
  simp only [matA, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_three, one_mul,
    Matrix.cons_val_one, neg_mul, Matrix.cons_val] at hx0 hx1 hx2 hu0 hu1 hu2
  fin_cases i
  · have key : (a - 1) * (a + 2) * (X 0 j - Xunique a 0 j) = 0 := by
      linear_combination (a ^ 2 - 1) * (hx0 - hu0) + (a - 1) * (hx1 - hu1) + (a - 1) * (hx2 - hu2)
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hne)
  · have key : (a - 1) * (a + 2) * (X 1 j - Xunique a 1 j) = 0 := by
      linear_combination (-2 * a - 1) * (hx0 - hu0) + (a - 1) * (hx1 - hu1) + (-3) * (hx2 - hu2)
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hne)
  · have key : (a - 1) * (a + 2) * (X 2 j - Xunique a 2 j) = 0 := by
      linear_combination (a + 2) * (hx0 - hu0) + (a + 2) * (hx2 - hu2)
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hne)

theorem p4_3 : p4_3_stmt := by
  intro X
  constructor
  · intro hX
    have e00 := congrFun (congrFun hX 0) 0
    have e10 := congrFun (congrFun hX 1) 0
    have e20 := congrFun (congrFun hX 2) 0
    have e01 := congrFun (congrFun hX 0) 1
    have e11 := congrFun (congrFun hX 1) 1
    have e21 := congrFun (congrFun hX 2) 1
    simp [Matrix.mul_apply, matA, matB, Fin.sum_univ_three] at e00 e10 e20 e01 e11 e21
    refine ⟨X 2 0, X 2 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro ⟨k₁, k₂, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, matA, matB, Fin.sum_univ_three] <;> ring

theorem p4 : p4_1_stmt ∧ p4_2_stmt ∧ p4_3_stmt := ⟨p4_1, p4_2, p4_3⟩

end

end awesome_exams.ma103.midterm.y2023_fall.p4
