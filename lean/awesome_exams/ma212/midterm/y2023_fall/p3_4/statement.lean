module

public import awesome_exams.ma212.midterm.y2023_fall.p3_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 解答题 3-4

原题面：联合分布律为
$P(0,0)=0.06,\ P(0,1)=0.15,\ P(0,2)=\alpha$；
$P(1,0)=\beta,\ P(1,1)=0.35,\ P(1,2)=0.21$。
(1) 求 $\alpha,\beta$ 的条件；(2) 若独立求 $\alpha,\beta$；
(3) 若独立求 $X,Y$ 的边缘分布律。

独立核算与答案：(1) $\alpha\ge0,\beta\ge0$ 且 $\alpha+\beta=23/100$。
(2) 独立时由 $(0,2)$ 格 $\alpha=(0.21+\alpha)^2$ 与 $\beta\ge0$ 得
$\alpha=9/100,\ \beta=7/50$。
(3) 边缘分布为 $P(X=0)=3/10,P(X=1)=7/10$；
$P(Y=0)=1/5,P(Y=1)=1/2,P(Y=2)=3/10$。
-/

/-- 解答题 3-4(1)：非负的 $\alpha,\beta$ 使联合表成为概率分布
当且仅当 $\alpha+\beta=23/100$。 -/
abbrev p3_4_1_stmt : Prop :=
  ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
    (IsProbabilityMeasure (joint34 α β) ↔ α + β = 23 / 100)

/-- 解答题 3-4(2)：在非负条件下，$X,Y$ 独立当且仅当
$\alpha=9/100$、$\beta=7/50$。 -/
abbrev p3_4_2_stmt : Prop :=
  ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
    (indep34 α β ↔ α = 9 / 100 ∧ β = 7 / 50)

/-- 解答题 3-4(3)：独立时两个边缘分布律分别为
$(3/10,7/10)$ 与 $(1/5,1/2,3/10)$。 -/
abbrev p3_4_3_stmt : Prop :=
  ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → indep34 α β →
    (joint34 α β).real {p : Fin 2 × Fin 3 | p.1 = 0} = 3 / 10 ∧
    (joint34 α β).real {p : Fin 2 × Fin 3 | p.1 = 1} = 7 / 10 ∧
    (joint34 α β).real {p : Fin 2 × Fin 3 | p.2 = 0} = 1 / 5 ∧
    (joint34 α β).real {p : Fin 2 × Fin 3 | p.2 = 1} = 1 / 2 ∧
    (joint34 α β).real {p : Fin 2 × Fin 3 | p.2 = 2} = 3 / 10

/-- 解答题 3-4 三个小问的合取。 -/
abbrev p3_4_stmt : Prop := p3_4_1_stmt ∧ p3_4_2_stmt ∧ p3_4_3_stmt

end

end awesome_exams.ma212.midterm.y2023_fall.p3_4
