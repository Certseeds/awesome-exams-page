module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_1

@[expose] public section

/-!
# MA212 2020 期中 解答题 3-1 的给定对象

题面：某射击队有 20 名射手，其中一、二、三、四级分别有 4、8、7、1 人；
各级射手通过选拔进入比赛的概率分别为 $0.9,0.7,0.5,0.2$。
求任选一名射手能进入比赛的概率。

答案：$129/200=0.645$。由全概率公式
$$\frac4{20}\cdot\frac9{10}+\frac8{20}\cdot\frac7{10}
+\frac7{20}\cdot\frac5{10}+\frac1{20}\cdot\frac2{10}
=\frac{36+56+35+2}{200}=\frac{129}{200}.$$
-/

/-- 各级别人数：一级 4、二级 8、三级 7、四级 1。 -/
noncomputable def levelCount31 : Fin 4 → ℝ :=
  ![4, 8, 7, 1]

/-- 各级别的通过概率：$9/10,7/10,5/10,2/10$。 -/
noncomputable def passProb31 : Fin 4 → ℝ :=
  ![9 / 10, 7 / 10, 5 / 10, 2 / 10]

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_1
