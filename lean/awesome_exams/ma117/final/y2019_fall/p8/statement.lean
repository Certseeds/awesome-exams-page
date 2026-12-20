module

public import awesome_exams.ma117.final.y2019_fall.p8.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p8

@[expose] public section

/-!
# 第 8 题

题面：$f(x)=e^{g(x)}$，$g(x)=\int_2^{x^2/2}\frac{t}{1+t^4}\,dt$，
求 $f'(2)$。结论为 $4/17$。
-/

/-- 第 8 题命题：$f'(2)=4/17$。 -/
abbrev p8_stmt : Prop :=
  deriv f8 2 = 4 / 17

end

end awesome_exams.ma117.final.y2019_fall.p8
