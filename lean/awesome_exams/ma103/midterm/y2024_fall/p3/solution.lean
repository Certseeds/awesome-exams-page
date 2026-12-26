module

public import awesome_exams.ma103.midterm.y2024_fall.p3.statement
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p3

@[expose] public section

theorem p3_a : p3_a_stmt := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [matA, pow_two, Matrix.mul_apply, Fin.sum_univ_three]

theorem p3_b : p3_b_stmt := by
  intro matX
  constructor
  · intro h
    have hfac : matX - matX * matA ^ 2 - matA * matX + matA * matX * matA ^ 2 =
        (1 - matA) * matX * (1 - matA ^ 2) := by
      noncomm_ring
    rw [hfac] at h
    let Lmat : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, -1; 1, 1, -1; 1, 1, 0]
    let Rmat : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, -1; 0, 1, 0; 1, 0, 0]
    have hL : Lmat * (1 - matA) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Lmat, matA, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    have hR : (1 - matA ^ 2) * Rmat = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Rmat, matA, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    have hLR : Lmat * Rmat = matX0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Lmat, Rmat, matX0, Matrix.mul_apply, Fin.sum_univ_three]
    calc matX = (Lmat * (1 - matA)) * matX * ((1 - matA ^ 2) * Rmat) := by
          rw [hL, hR, one_mul, mul_one]
      _ = Lmat * ((1 - matA) * matX * (1 - matA ^ 2)) * Rmat := by
          noncomm_ring
      _ = Lmat * 1 * Rmat := by rw [h]
      _ = matX0 := by rw [mul_one]; exact hLR
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [matX0, matA, pow_two, Matrix.mul_apply, Fin.sum_univ_three]

end

end awesome_exams.ma103.midterm.y2024_fall.p3
