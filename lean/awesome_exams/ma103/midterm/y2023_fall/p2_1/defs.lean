module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p2_1

open scoped Matrix

@[expose] public section

/-- 所有 `7 × 7` 实反对称矩阵（`Aᵀ = -A`）构成的线性子空间。 -/
def W : Submodule ℝ (Matrix (Fin 7) (Fin 7) ℝ) where
  carrier := {A | Aᵀ = -A}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [Matrix.transpose_add, hA, hB, neg_add]
  smul_mem' := by
    intro c A hA
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [Matrix.transpose_smul, hA, smul_neg]

end

end awesome_exams.ma103.midterm.y2023_fall.p2_1
