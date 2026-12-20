module

public import awesome_exams.ma103.final.y2022_fall.p1_3.statement
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.CategoryTheory.Category.Init

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p1_3

open scoped Matrix

public section

theorem p1_3 : p1_3_stmt := by
  intro n A hA
  have hHer : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    simpa using hA
  let U : Matrix (Fin n) (Fin n) ℝ := hHer.eigenvectorUnitary
  have hUorth' : Uᵀ * U = 1 := by
    have hstar : star (hHer.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        (hHer.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hHer.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hstar
  have hUorth : IsOrthogonal U := hUorth'
  let d : Fin n → ℝ := fun i => hHer.eigenvalues i
  have hspec : A = U * Matrix.diagonal d * Uᵀ := by
    have h := hHer.spectral_theorem
    simpa [U, d, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Function.comp_def] using h
  have hdiag : Uᵀ * A * U = Matrix.diagonal d := by
    rw [hspec]
    calc Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by
          noncomm_ring
      _ = Matrix.diagonal d := by
          rw [hUorth', Matrix.one_mul, Matrix.mul_one]
  exact ⟨U, d, hUorth, hdiag⟩

end

end awesome_exams.ma103.final.y2022_fall.p1_3
