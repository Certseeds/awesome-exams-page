module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p2_2

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 2-2

题面：设 $A, B$ 为 $n \times n$ 实矩阵，$|A| = 4$，$|B| = 3$，$|A^{-1} + B| = 2$，
求 $|A + B^{-1}|$。

由 $|A| = 4 \ne 0$、$|B| = 3 \ne 0$ 知 $A, B$ 均可逆。计算
$$|A^{-1} + B| = |A^{-1}(I + AB)| = \frac{1}{4}|I + AB| = 2,$$
故 $|I + AB| = 8$。又
$$A + B^{-1} = (I + AB) B^{-1},$$
从而
$$|A + B^{-1}| = |I + AB|\cdot |B^{-1}| = 8 \cdot \frac{1}{3} = \frac{8}{3}.$$
-/

/-- 2-2：若 $A, B$ 为 $n \times n$ 实矩阵且 $|A| = 4$、$|B| = 3$、$|A^{-1} + B| = 2$，
则 $|A + B^{-1}| = 8/3$。 -/
abbrev p2_2_stmt : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    A.det = 4 → B.det = 3 → (A⁻¹ + B).det = 2 → (A + B⁻¹).det = 8 / 3

end

end awesome_exams.ma103.final.y2024_spring.p2_2
