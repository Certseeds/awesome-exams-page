module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p1_5

open scoped Matrix

@[expose] public section

/-- 由置换 $\sigma \in S_3$ 确定的 $3 \times 3$ 置换矩阵：第 $(i, \sigma(i))$ 元为 $1$，
其余元素为 $0$。 -/
def permMat (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if σ i = j then 1 else 0

/-- 谓词 `IsPermutationMatrix A`：$A$ 是某个 $3 \times 3$ 置换矩阵。 -/
def IsPermutationMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), A = permMat σ

end

end awesome_exams.ma103.final.y2024_spring.p1_5
