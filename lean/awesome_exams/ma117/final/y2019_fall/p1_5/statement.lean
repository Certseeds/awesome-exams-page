module

public import awesome_exams.ma117.final.y2019_fall.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p1_5

open Filter
open scoped Topology

@[expose] public section

/-!
# 第 1(5) 题（判断题，结论为假）

原陈述：在题设条件下，若 $\lim_{x\to a}f'(x)/g'(x)$ 不存在，
则 $\lim_{x\to a}f(x)/g(x)$ 也不存在。

该命题为假；本命题形式化其否定：所述全称陈述不成立。
反例见 `defs.lean`（$f(x)=x^2\sin(1/x)$，$g(x)=x$，$a=0$）。
-/

/-- 第 1(5) 题命题（结论为假）：洛必达法则的逆命题不成立。 -/
abbrev p1_5_stmt : Prop :=
  ¬ lhopitalConverseStatement

end

end awesome_exams.ma117.final.y2019_fall.p1_5
