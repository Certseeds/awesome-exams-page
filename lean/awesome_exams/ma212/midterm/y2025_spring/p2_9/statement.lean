module

public import awesome_exams.ma212.midterm.y2025_spring.p2_9.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_9

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-9

原题面：$X,Y$ 相互独立，$X$ 以概率 $0.5$ 取 $1,2$，$Y$ 以概率 $0.5$
取 $0,1$。令 $Z=X+Y$，求 $P(Z=2)$。

独立核算与答案：$Z=2$ 的两种情形为 $(X,Y)=(1,1)$ 与 $(2,0)$，
故 $P(Z=2)=\frac12\cdot\frac12+\frac12\cdot\frac12=\frac12$。
-/

/-- 填空题 2-9：独立离散变量下 $P(X+Y=2)=1/2$。 -/
abbrev p2_9_stmt : Prop :=
  IsProbabilityMeasure space29 ∧
    space29.real {p : Fin 2 × Fin 2 | zVal29 p = 2} = 1 / 2

end

end awesome_exams.ma212.midterm.y2025_spring.p2_9
