module

public import awesome_exams.ma127.final.y2022_spring.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p1_1

@[expose] public section

/-!
# MA127 2022 春 期末 选择题 1-1

题面：幂级数 $\sum_{n=1}^{\infty}\frac{x^n}{n\,3^n}$ 的收敛区间是

- (A) $[-1/3, 1/3]$
- (B) $[-1/3, 1/3)$
- (C) $[-3, 3]$
- (D) $[-3, 3)$

正确选项为 (D)：收敛半径 $R=3$，在 $x=3$ 处为调和级数发散，
在 $x=-3$ 处为交错调和级数收敛，故收敛区间为 $[-3,3)$。
-/

/-- 1-1 题：该幂级数的收敛点集恰为 $[-3,3)$。 -/
abbrev p1_1_stmt : Prop :=
  ∀ x : ℝ, convergesAt x ↔ x ∈ Set.Ico (-3 : ℝ) 3

end

end awesome_exams.ma127.final.y2022_spring.p1_1
