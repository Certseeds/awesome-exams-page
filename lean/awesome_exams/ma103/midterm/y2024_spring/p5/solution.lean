module

public import awesome_exams.ma103.midterm.y2024_spring.p5.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_spring.p5

open scoped Matrix

@[expose] public section

/-- 第 (A) 问：表示矩阵 `Mrep` 作用于坐标向量。 -/
theorem p5_1 : p5_1_stmt := by
  intro a b c d
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Tmat, matA5, Mrep, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- 第 (B) 问：核中仅有零矩阵。 -/
theorem p5_2 : p5_2_stmt := by
  intro B
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Tmat, matA5, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two] at h00 h01 h10 h11 ⊢ <;> linarith
  · rintro rfl
    simp [Tmat]

/-- 第 (C) 问：方程 `Tmat C = !![1, 2; 3, 4]` 的唯一解为 `C0`。 -/
theorem p5_3 : p5_3_stmt := by
  intro C
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Tmat, matA5, C0, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two] at h00 h01 h10 h11 ⊢ <;> linarith
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Tmat, matA5, C0, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- 第五大题总命题。 -/
theorem p5 : p5_stmt := ⟨p5_1, p5_2, p5_3⟩

end

end awesome_exams.ma103.midterm.y2024_spring.p5
