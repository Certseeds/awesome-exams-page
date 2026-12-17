module

public import awesome_exams.ma111.final.y2024_spring.p6_3.statement
import awesome_exams.ma111.final.y2024_spring.p5.solution

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option linter.style.header false
set_option linter.dupNamespace false

open scoped Matrix

namespace awesome_exams.ma111.final.y2024_spring.p6_3

open awesome_exams.ma111.final.y2024_spring.p6
open awesome_exams.ma111.final.y2024_spring.p5

public section

/-- 2024 春期末 第 6 题（6-3）：酉矩阵存在斜 Hermite 的对数。

设 `A` 是 `n × n` 复酉矩阵（`Aᴴ * A = 1`）。由已证的 `p5.p5_3`（正规矩阵酉可对角化），
`A` 是正规矩阵，故存在酉矩阵 `U` 与 `d : Fin n → ℂ` 使 `Uᴴ * A * U = diagonal d`，
即 `A = U * diagonal d * Uᴴ`。由 `A`、`U` 酉可得 `diagonal d` 酉，从而每个
`star (d j) * d j = 1`，即 `‖d j‖ = 1`。于是对每个 `j` 取实数 `θ j` 使
`exp (θ j * I) = d j`（`Complex.norm_eq_one_iff`），令
`B = U * diagonal (fun j => (θ j : ℂ) * I) * Uᴴ`。

- `B` 斜 Hermite：`Bᴴ = U * diagonal (star v) * Uᴴ`，而 `star ((θ j : ℂ) * I) = -((θ j : ℂ) * I)`，
  故 `Bᴴ = -B`。
- `mexp B = A`：因为 `U` 可逆且 `U⁻¹ = Uᴴ`，`Matrix.exp_conj` 与 `Matrix.exp_diagonal`
  给出 `exp B = U * diagonal (fun j => exp ((θ j : ℂ) * I)) * Uᴴ = U * diagonal d * Uᴴ = A`。 -/
theorem p6_3 : p6_3_stmt := by
  intro n A hA
  change Aᴴ * A = 1 at hA
  have hAA : A * Aᴴ = 1 := (mul_eq_one_comm (a := A) (b := Aᴴ)).mpr hA
  have hAnorm : p5.IsNormal A := by
    change Aᴴ * A = A * Aᴴ
    rw [hA, hAA]
  obtain ⟨U, hU, d, hD⟩ := p5.p5_3 n A hAnorm
  change Uᴴ * U = 1 at hU
  have hUU : U * Uᴴ = 1 := (mul_eq_one_comm (a := U) (b := Uᴴ)).mpr hU
  have hUinv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hU
  have hUunit : IsUnit U := IsUnit.of_mul_eq_one Uᴴ hUU
  -- express A in terms of U * diagonal d * Uᴴ
  have hAeq : A = U * Matrix.diagonal d * Uᴴ := by
    calc A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hUU]; simp
      _ = U * (Uᴴ * A * U) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * Uᴴ := by rw [hD]
  -- diagonal d is unitary
  have hDunitary : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := by
    have h : (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) = 1 := by
      calc (Uᴴ * A * U)ᴴ * (Uᴴ * A * U)
          = (Uᴴ * Aᴴ * U) * (Uᴴ * A * U) := by
              simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.mul_assoc]
        _ = Uᴴ * Aᴴ * (U * Uᴴ) * A * U := by simp [Matrix.mul_assoc]
        _ = Uᴴ * Aᴴ * A * U := by rw [hUU]; simp [Matrix.mul_assoc]
        _ = Uᴴ * (Aᴴ * A) * U := by simp [Matrix.mul_assoc]
        _ = Uᴴ * U := by rw [hA]; simp
        _ = 1 := hU
    rwa [hD] at h
  -- the diagonal entries of diagonal d have norm 1
  have hdiag1 : ∀ j, star (d j) * d j = 1 := by
    have h1 : Matrix.diagonal (fun j => star (d j) * d j) = 1 := by
      rw [← Matrix.diagonal_mul_diagonal]
      have h1' : Matrix.diagonal (star d) * Matrix.diagonal d = 1 := by
        rw [← Matrix.diagonal_conjTranspose]
        exact hDunitary
      exact h1'
    intro j
    have h2 : Matrix.diagonal (fun j => star (d j) * d j) =
        Matrix.diagonal (fun _ : Fin n => (1 : ℂ)) := by
      simpa using h1
    exact (Matrix.diagonal_eq_diagonal_iff.mp h2) j
  have hnorm : ∀ j, ‖d j‖ = 1 := by
    intro j
    have h := congrArg (fun z : ℂ => ‖z‖) (hdiag1 j)
    simp only [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg (d j)]
  -- choose arguments θ j with exp (θ j * I) = d j
  classical
  let θ : Fin n → ℝ := fun j => Classical.choose ((Complex.norm_eq_one_iff (d j)).mp (hnorm j))
  have hθ : ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = d j := fun j =>
    Classical.choose_spec ((Complex.norm_eq_one_iff (d j)).mp (hnorm j))
  let v : Fin n → ℂ := fun j => (θ j : ℂ) * Complex.I
  let B : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal v * Uᴴ
  refine ⟨B, ?_, ?_⟩
  · -- B is skew-Hermitian: Bᴴ = -B
    change (U * Matrix.diagonal v * Uᴴ)ᴴ = -(U * Matrix.diagonal v * Uᴴ)
    have hBstar : (U * Matrix.diagonal v * Uᴴ)ᴴ = U * Matrix.diagonal (star v) * Uᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have hstar_v : ∀ j, star (v j) = -v j := by
      intro j
      change star ((θ j : ℂ) * Complex.I) = -((θ j : ℂ) * Complex.I)
      have hI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
      have hR : star ((θ j : ℂ)) = (θ j : ℂ) := Complex.conj_ofReal (θ j)
      rw [star_mul, hI, hR]
      ring
    have hdv : Matrix.diagonal (star v) = -Matrix.diagonal v := by
      rw [Matrix.diagonal_neg]
      congr 1
      funext j
      change star (v j) = -v j
      exact hstar_v j
    rw [hBstar, hdv, Matrix.mul_neg, Matrix.neg_mul]
  · -- mexp B = A
    change NormedSpace.exp B = A
    have hB_U : B = U * Matrix.diagonal v * U⁻¹ := by
      change U * Matrix.diagonal v * Uᴴ = U * Matrix.diagonal v * U⁻¹
      rw [hUinv]
    have hexpB : NormedSpace.exp B =
        U * Matrix.diagonal (NormedSpace.exp v) * U⁻¹ := by
      rw [hB_U, Matrix.exp_conj U (Matrix.diagonal v) hUunit, Matrix.exp_diagonal]
    have hexp_diag : Matrix.diagonal (NormedSpace.exp v) = Matrix.diagonal d := by
      congr 1
      funext j
      rw [Pi.exp_def]
      change NormedSpace.exp (v j) = d j
      rw [← Complex.exp_eq_exp_ℂ]
      exact hθ j
    rw [hexpB, hexp_diag, hUinv]
    exact hAeq.symm

end

end awesome_exams.ma111.final.y2024_spring.p6_3
