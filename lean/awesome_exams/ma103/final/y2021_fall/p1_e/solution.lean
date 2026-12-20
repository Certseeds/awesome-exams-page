module

public import awesome_exams.ma103.final.y2021_fall.p1_e.statement
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2021_fall.p1_e

open scoped Matrix

public section

private lemma rot90_apply (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 v = !₂[-(v 1), v 0] := by
  ext i
  fin_cases i <;>
    simp [rot90, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_two]

private lemma rot90_adjoint : rot90.adjoint = -rot90 := by
  rw [rot90, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hmat : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).conjTranspose =
      -(!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose, Matrix.transpose, Matrix.neg_apply]
  rw [hmat]
  exact map_neg (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2))
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)

theorem p1_e : p1_e_stmt := by
  have hnorm : IsNormalOperator rot90 := by
    unfold IsNormalOperator
    rw [rot90_adjoint, mul_neg, neg_mul]
  refine ⟨hnorm, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨μ, hμ⟩ := hb 0
  have key : ∀ (v : EuclideanSpace ℝ (Fin 2)) (μ : ℝ), rot90 v = μ • v → v = 0 := by
    intro v μ hv
    rw [rot90_apply] at hv
    have h0 : -v 1 = μ * v 0 := by
      simpa [PiLp.smul_apply] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hv
    have h1 : v 0 = μ * v 1 := by
      simpa [PiLp.smul_apply] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hv
    have hv0 : v 0 = 0 := by
      have hv1' : v 1 = -(μ * v 0) := by linarith [h0]
      have h' : v 0 = -(μ * (μ * v 0)) := by
        calc
          v 0 = μ * v 1 := h1
          _ = μ * (-(μ * v 0)) := by rw [hv1']
          _ = -(μ * (μ * v 0)) := by ring
      have h : (1 + μ ^ 2) * v 0 = 0 := by
        calc
          (1 + μ ^ 2) * v 0 = v 0 + μ * (μ * v 0) := by ring
          _ = 0 := by linarith [h']
      have hpos : (0 : ℝ) < 1 + μ ^ 2 := by nlinarith [sq_nonneg μ]
      exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hpos)
    have hv1 : v 1 = 0 := by
      rw [hv0, mul_zero] at h0
      linarith [h0]
    ext i
    fin_cases i
    · simpa using hv0
    · simpa using hv1
  exact b.ne_zero 0 (key (b 0) μ hμ)

end

end awesome_exams.ma103.final.y2021_fall.p1_e
