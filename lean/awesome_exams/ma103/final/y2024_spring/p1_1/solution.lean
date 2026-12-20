module

public import awesome_exams.ma103.final.y2024_spring.p1_1.statement

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p1_1

open scoped Matrix

public section

private lemma one_eigenvalue_eq_one {m : ℕ} {μ : ℝ}
    (h : IsEigenvalue (1 : Matrix (Fin m) (Fin m) ℝ) μ) : μ = 1 := by
  rcases h with ⟨v, hv, hmul⟩
  have hvmul : ∀ i, v i = μ * v i := by
    intro i
    have hi := congrFun hmul i
    simpa [Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] using hi
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (funext hcon)
  have hsub : (1 - μ) * v i = 0 := by
    rw [sub_mul, one_mul]
    exact sub_eq_zero.mpr (hvmul i)
  have h1m : 1 - μ = 0 := (mul_eq_zero.mp hsub).resolve_right hi
  linarith

theorem p1_1 : p1_1_stmt := by
  refine ⟨2, (1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.isSymm_one, ?_⟩
  rintro ⟨e, heinj, heeig⟩
  have h0 : e 0 = 1 := one_eigenvalue_eq_one (heeig 0)
  have h1 : e 1 = 1 := one_eigenvalue_eq_one (heeig 1)
  have h01 : (0 : Fin 2) = 1 := heinj (h0.trans h1.symm)
  exact absurd h01 (by decide)

end

end awesome_exams.ma103.final.y2024_spring.p1_1
