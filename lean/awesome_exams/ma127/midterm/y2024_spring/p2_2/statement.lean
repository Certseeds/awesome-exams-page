module

public import awesome_exams.ma127.midterm.y2024_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p2_2

@[expose] public section

/-!
# MA127 2024 春 期中 填空题 2-2

原题面：点 $(3,2,1)$ 到直线
$x=1+t,\ y=2+2t,\ z=3-2t$ 的距离为 $\underline{\quad\quad\quad}$。

答案：$2$。设 $P=(3,2,1)$、$L(t)=(1+t,2+2t,3-2t)$，则
$$|L(t)-P|=\sqrt{(t-2)^2+(2t)^2+(2-2t)^2}
 =\sqrt{9(t-\tfrac23)^2+4},$$
最小值在 $t=\frac23$ 处取得，为 $2$。

形式化约定：
- 距离函数 `dist22` 见 `defs.lean`；
- 命题用 `IsLeast (Set.range dist22) 2` 表示 $2$ 是距离函数的最小值
  （既可达到又是下界）。
-/

/-- 第 2-2 题：点 $(3,2,1)$ 到直线 $x=1+t,\ y=2+2t,\ z=3-2t$ 的距离为 $2$。 -/
abbrev p2_2_stmt : Prop :=
  IsLeast (Set.range dist22) 2

end

end awesome_exams.ma127.midterm.y2024_spring.p2_2
