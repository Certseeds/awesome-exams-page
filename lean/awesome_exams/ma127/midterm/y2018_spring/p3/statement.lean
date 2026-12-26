module

public import awesome_exams.ma127.midterm.y2018_spring.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p3

@[expose] public section

/-!
# MA127 2018 春 期中 第三题（点到直线的距离）

原题面：求点 $(1,1,5)$ 到直线
$$L:\ x=1+t,\quad y=3-t,\quad z=2t$$
的距离。

答案：$\sqrt5$（交点为参数 $t=2$ 的 $L(2)=(3,1,4)$）。

形式化约定：
- 距离函数 `dist3` 见 `defs.lean`，$d(t)=\sqrt{t^2+(2-t)^2+(2t-5)^2}$；
- 命题用 `IsLeast (Set.range dist3) (Real.sqrt 5)` 表示 $\sqrt5$
  既是距离的可达值、也是所有距离的下界（即最小距离）。
-/

/-- 第 3 题：点 $(1,1,5)$ 到直线 $L$ 的最小距离为 $\sqrt5$。 -/
abbrev p3_stmt : Prop :=
  IsLeast (Set.range dist3) (Real.sqrt 5)

end

end awesome_exams.ma127.midterm.y2018_spring.p3
