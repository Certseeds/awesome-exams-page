module

public import awesome_exams.ma103.final.y2024_spring.p2_3.defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p2_3

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 2-3

题面：设 $A$ 为 $3 \times 3$ 矩阵，$|A| = -5$ 且 $A^2 + 4A - 5I = 0$，
求 $A$ 的三个特征值。

由 $A^2 + 4A - 5I = (A - I)(A + 5I) = 0$ 知 $A$ 的极小多项式整除
$(t - 1)(t + 5)$，故 $A$ 的特征值只能是 $1$ 或 $-5$。
特征多项式为三次首一多项式，其三个根均属于 $\{1, -5\}$；
由常数项 $(-1)^3 |A| = 5$ 及 $|A| = -5$ 检验各重数组合，
只有 $(t - 1)^2 (t + 5)$ 的常数项为 $1^2 \cdot 5 = 5$。
（直接由特征值乘积 $\lambda_1 \lambda_2 \lambda_3 = |A| = -5$ 也可得同样结论：
三个数取自 $\{1, -5\}$ 且乘积为 $-5$，只能是 $1, 1, -5$。）
故三个特征值为 $1, 1, -5$（含重数），特征多项式为 $(t-1)^2(t+5)$。
-/

/-- 2-3：若 $3 \times 3$ 实矩阵 $A$ 满足 $|A| = -5$ 且 $A^2 + 4A - 5I = 0$，
则其特征多项式为 $(X - 1)^2 (X + 5)$，即三个特征值（含重数）为 $1, 1, -5$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
    A.det = -5 → SatisfiesPoly A →
      A.charpoly =
        (Polynomial.X - Polynomial.C 1) ^ 2 * (Polynomial.X - Polynomial.C (-5))

end

end awesome_exams.ma103.final.y2024_spring.p2_3
