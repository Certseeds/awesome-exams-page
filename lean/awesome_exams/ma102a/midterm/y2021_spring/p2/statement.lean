module

public import awesome_exams.ma102a.midterm.y2021_spring.p2.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p2

@[expose] public section

/-!
# MA102a 2021 春 期中 第二题：命题陈述

对任意 $0 < a < +\infty$，按 `IsLimitAtInfY` 给出的 $\varepsilon$-$\delta$-$M$ 定义，
$\lim_{x \to a, y \to +\infty} \frac{2x^5 + 3xy^2}{x + y^2} = 3a$。
-/

/-- 第二题命题：$\forall a > 0,\ \lim_{x \to a, y \to +\infty} f(x, y) = 3a$
（按 $\varepsilon$-$\delta$-$M$ 定义）。 -/
abbrev p2_stmt : Prop :=
  ∀ a : ℝ, 0 < a → IsLimitAtInfY f a (3 * a)

end

end awesome_exams.ma102a.midterm.y2021_spring.p2
