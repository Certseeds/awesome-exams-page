module

public import awesome_exams.ma117.final.y2019_fall.p3.defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p3

@[expose] public section

/-!
# 第 3 题

题面：分段函数 $f$ 在 $x=\frac{\pi}{4}$ 处可微，求参数 $a,b$。
结论为 $a=2\sqrt2$，$b=1$；本命题断言可微性与此参数取值等价。
-/

/-- 第 3 题命题：$f$ 在 $x=\frac{\pi}{4}$ 处可微当且仅当
$a=2\sqrt2$ 且 $b=1$。 -/
abbrev p3_stmt : Prop :=
  ∀ a b : ℝ,
    DifferentiableAt ℝ (piecewiseF a b) (Real.pi / 4) ↔
      a = 2 * Real.sqrt 2 ∧ b = 1

end

end awesome_exams.ma117.final.y2019_fall.p3
