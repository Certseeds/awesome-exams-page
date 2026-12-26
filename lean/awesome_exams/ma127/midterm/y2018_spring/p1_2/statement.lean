module

public import awesome_exams.ma127.midterm.y2018_spring.p1_2.defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_2

@[expose] public section

/-!
# MA127 2018 春 期中 判断题 1-2

原题面：设
$$f(x,y)=\begin{cases}\dfrac{xy}{x^2+y^2},&(x,y)\ne(0,0),\\ 0,&(x,y)=(0,0),\end{cases}$$
则 $f$ 在 $(0,0)$ 处连续。

答案：**错**。沿 $y=kx$（$k\ne0$）时 $f=\dfrac{k}{1+k^2}$，
沿 $y=0$ 时 $f=0$；不同路径极限不同（如沿 $y=x$ 得 $\frac12$），
故 $f$ 在 $(0,0)$ 不连续。

形式化约定：函数见 `defs.lean` 中的 `f12`；命题断言其在原点不连续。
-/

/-- 第 1-2 题（判断为假）：$f12$ 在 $(0,0)$ 处不连续。 -/
abbrev p1_2_stmt : Prop :=
  ¬ ContinuousAt f12 (0, 0)

end

end awesome_exams.ma127.midterm.y2018_spring.p1_2
