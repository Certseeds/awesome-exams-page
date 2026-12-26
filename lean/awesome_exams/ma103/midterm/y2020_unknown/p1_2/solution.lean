module

public import awesome_exams.ma103.midterm.y2020_unknown.p1_2.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2020_unknown.p1_2

open scoped Matrix

public section

private lemma cols_linearIndependent
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hAB : A * B = 1) :
    LinearIndependent ℝ (fun j : Fin m => fun i : Fin n => B i j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hmul : Matrix.mulVec B g = 0 := by
    funext i
    have hi := congrFun hg i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  have hA := congrArg (fun v : Fin n → ℝ => Matrix.mulVec A v) hmul
  rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec, Matrix.mulVec_zero] at hA
  exact congrFun hA j

theorem p1_2 : p1_2_stmt := by
  intro m n A B hAB
  refine ⟨?_, cols_linearIndependent A B hAB⟩
  have hT : Bᵀ * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]
  exact cols_linearIndependent Bᵀ Aᵀ hT

end

end awesome_exams.ma103.midterm.y2020_unknown.p1_2
