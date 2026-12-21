module

public import awesome_exams.ma127.final.y2019_spring.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p1_2

@[expose] public section

/-!
# MA127 2019 春 期末 判断题 1-2

原题面：平面 $x+y-2z=1$ 与平面 $x+y+z=1$ 垂直。

答案：**对**。法向量 $\mathbf n_1=(1,1,-2)$、$\mathbf n_2=(1,1,1)$，
点积 $\mathbf n_1\cdot\mathbf n_2=1+1-2=0$，故两法向量正交，两平面垂直。

形式化约定：
- 两平面的法向量见 `defs.lean` 的 `normal1_2`、`normal2_2`；
- `PlanePerpendicular` 按两法向量点积为零定义；
- 命题直接断言该垂直关系成立。
-/

/-- 第 1-2 题（判断为真）：平面 $x+y-2z=1$ 与 $x+y+z=1$ 垂直。 -/
abbrev p1_2_stmt : Prop :=
  PlanePerpendicular normal1_2 normal2_2

end

end awesome_exams.ma127.final.y2019_spring.p1_2
