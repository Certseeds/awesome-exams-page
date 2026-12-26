module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import awesome_exams.ma212.midterm.y2020_unknown.p3_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_1

@[expose] public section

/-!
# MA212 2020 期中 解答题 3-1

原题面：一个射击队有 20 名射手，其中一级 4 人、二级 8 人、三级 7 人、
四级 1 人。各级射手通过选拔进入比赛的概率分别为
$0.9,0.7,0.5,0.2$。计算随机抽取一名射手能够进入比赛的概率。

答案：$\frac{129}{200}=0.645$。按全概率公式
$$P(\text{进入})
=\frac4{20}\cdot\frac9{10}+\frac8{20}\cdot\frac7{10}
+\frac7{20}\cdot\frac5{10}+\frac1{20}\cdot\frac2{10}
=\frac{129}{200}.$$
-/

/-- 解答题 3-1：按各级人数与通过概率加权的全概率为
$129/200$。 -/
abbrev p3_1_stmt : Prop :=
  ∑ l : Fin 4, (levelCount31 l / 20) * passProb31 l = 129 / 200

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_1
