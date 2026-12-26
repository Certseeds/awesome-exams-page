module

public import awesome_exams.ma102a.midterm.y2024_spring.p1_4.defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p1_4

@[expose] public section

/-!
# MA102a 2024 春 期中 第 1-4 题

原题面：计算曲线 $x=a\cos t, y=b\sin t, z=0$ 的曲率，
其中 $0<b<a, 0 \leq t \leq 2\pi$，并指出曲率的最大值与最小值。

参考结果：曲率 $\kappa(t)=\frac{ab}{(a^2\sin^2 t+b^2\cos^2 t)^{3/2}}$（定义为 `curv a b t`），
最小值为 $\frac{b}{a^2}$（在 $t=\frac{\pi}{2}$ 等处取得），
最大值为 $\frac{a}{b^2}$（在 $t=0$ 或 $t=\pi$ 处取得）。
-/

/-- 第 1-4 题：在 $0<b<a$ 下，曲率 `curv a b t` 在 $[0, 2\pi]$
上处处介于 $b/a^2$ 与 $a/b^2$ 之间，且这两个下界与上界分别能取到。 -/
abbrev p1_4_stmt : Prop :=
  ∀ a b : ℝ, 0 < b → b < a →
    (∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      b / a ^ 2 ≤ curv a b t ∧ curv a b t ≤ a / b ^ 2) ∧
    (∃ tmin ∈ Set.Icc (0 : ℝ) (2 * Real.pi), curv a b tmin = b / a ^ 2) ∧
    (∃ tmax ∈ Set.Icc (0 : ℝ) (2 * Real.pi), curv a b tmax = a / b ^ 2)

end

end awesome_exams.ma102a.midterm.y2024_spring.p1_4
