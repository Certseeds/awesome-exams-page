module

public import awesome_exams.ma212.midterm.y2025_spring.p2_8.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_8

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-8

原题面：$(X,Y)$ 的联合密度为 $k$ 在区域 $0<x^2<y<x<1$ 上，
其他为 $0$。求常数 $k$。

独立核算与答案：区域 $0<x<1,\ x^2<y<x$ 的面积为
$$\int_0^1(x-x^2)\,dx=\frac12-\frac13=\frac16.$$
归一化 $k\cdot\frac16=1$ 给出 $k=6$。
-/

/-- 填空题 2-8：候选密度归一化为概率测度当且仅当 $k=6$。 -/
abbrev p2_8_stmt : Prop :=
  IsProbabilityMeasure (jointMeasure28 6) ∧
    (∀ k : ℝ, IsProbabilityMeasure (jointMeasure28 k) ↔ k = 6)

end

end awesome_exams.ma212.midterm.y2025_spring.p2_8
