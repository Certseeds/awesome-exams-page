module

public import awesome_exams.ma107.midterm.y2025_fall.p5.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p5

open Polynomial

open scoped Matrix

public section

/-- 辅助计算：$T(1) = X - 1$。 -/
private lemma T_basisB_zero (K : Type*) [Field K] :
    ((T K (basisB K 0) : W K) : K[X]) = X - 1 := by
  simp [T, basisB]

/-- 辅助计算：$T(X) = X^2 - X$。 -/
private lemma T_basisB_one (K : Type*) [Field K] :
    ((T K (basisB K 1) : W K) : K[X]) = X ^ 2 - X := by
  simp [T, basisB]
  ring

/-- 辅助计算：$T(X^2) = X^3 - X^2$。 -/
private lemma T_basisB_two (K : Type*) [Field K] :
    ((T K (basisB K 2) : W K) : K[X]) = X ^ 3 - X ^ 2 := by
  simp [T, basisB]
  ring

/-- 第 5(i) 题：$T(1), T(X), T(X^2)$ 在有序基 $C$ 下的坐标向量。 -/
theorem p5_1 : p5_1_stmt := by
  intro K hK
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i
    fin_cases i <;>
      simp [coordC, T_basisB_zero, T_basisB_one, T_basisB_two,
        Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]

/-- 第 5(ii) 题：$T$ 在有序基 $B, C$ 下的矩阵表示 $M_{B,C}(T)$。 -/
theorem p5_2 : p5_2_stmt := by
  intro K hK
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixBC, coordC, T_basisB_zero, T_basisB_one, T_basisB_two,
      Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]

/-- 第 5(iii) 题：$f(X) = 1 + 2X + 3X^2$ 在 $T$ 下的像。 -/
theorem p5_3 : p5_3_stmt := by
  intro K hK
  simp [T, f0]
  ring

/-- 第 5(iv) 题：$T$ 在有序基 $B, D$ 下的矩阵表示 $M_{B,D}(T)$。 -/
theorem p5_4 : p5_4_stmt := by
  intro K hK
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixBD, coordD, T_basisB_zero, T_basisB_one, T_basisB_two,
      Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]

end

end awesome_exams.ma107.midterm.y2025_fall.p5
