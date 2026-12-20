module

public import awesome_exams.ma103.final.y2023_fall.p2_1.defs
public import Mathlib.Algebra.Polynomial.Roots

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p2_1

open scoped Matrix

@[expose] public section

/-- 第 2-1 题：对任意维数 $n$ 与任意非零实列向量 $u$，矩阵 $A = I + u u^{\top}$ 的特征多项式
为 $(x - (1 + u^{\top}u))(x - 1)^{n-1}$；不同特征值为 $1 + u^{\top}u$（代数重数 $1$）与
$1$（代数重数 $n-1$），且特征多项式的根只可能是这两个值。 -/
abbrev p2_1_stmt : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℝ), u ≠ 0 →
    (matA u).charpoly =
        (Polynomial.X - Polynomial.C (1 + dotSelf u)) *
          (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (n - 1) ∧
      algMult (matA u) (1 + dotSelf u) = 1 ∧
      algMult (matA u) (1 : ℝ) = n - 1 ∧
      (∀ a : ℝ, a ∈ (matA u).charpoly.roots → a = 1 + dotSelf u ∨ a = 1)

end

end awesome_exams.ma103.final.y2023_fall.p2_1
