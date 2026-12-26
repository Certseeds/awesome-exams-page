module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p2

@[expose] public section

/-!
# MA102a 2021 春 期中 第二题：定义与极限对象

原题面：给出 $\lim_{x \to a, y \to +\infty} f(x, y) = A$（$0 < a < +\infty$）的定义，
并用此定义证明 $\lim_{x \to a, y \to +\infty} \frac{2x^5 + 3xy^2}{x + y^2} = 3a$。
-/

/-- 二元函数在 $x \to a$（去心）且 $y \to +\infty$ 时趋于 $A$ 的
$\varepsilon$-$\delta$-$M$ 定义：
$\forall \varepsilon > 0,\ \exists \delta > 0,\ \exists M > 0,\ \forall x\ y,\
(0 < |x-a| \land |x-a| < \delta \land y > M \to |f(x,y) - A| < \varepsilon)$。 -/
def IsLimitAtInfY (f : ℝ × ℝ → ℝ) (a A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ, 0 < M ∧
    ∀ x y : ℝ, 0 < |x - a| → |x - a| < δ → M < y → |f (x, y) - A| < ε

/-- 被考察的二元函数 $f(x, y) = \dfrac{2x^5 + 3xy^2}{x + y^2}$。 -/
noncomputable def f (p : ℝ × ℝ) : ℝ :=
  (2 * p.1 ^ 5 + 3 * p.1 * p.2 ^ 2) / (p.1 + p.2 ^ 2)

end

end awesome_exams.ma102a.midterm.y2021_spring.p2
