module

public import awesome_exams.ma127.midterm.y2023_spring.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p1_3

@[expose] public section

/-!
# MA127 2023 春 期中 选择题 1-3

原题面（回忆版）：设
$$f(x,y)=\begin{cases}\ln(1+xy),& x\ne0,\\ a,& x=0.\end{cases}$$
选项涉及 $f$ 在 $(0,2)$、$(0,1)$ 处的连续性及 $a=1,2$ 的取值。
答案：**(C)** 若 $a=1$，则 $f(x,y)$ 在 $(0,1)$ 连续。

注：回忆版题面漏写 `/x`；答案推导实际按
$f(x,y)=\ln(1+xy)/x$（$x\ne0$）计算：
$$\lim_{(x,y)\to(0,1)}\frac{\ln(1+xy)}{x}
 =\lim_{(x,y)\to(0,1)}\frac{\ln(1+xy)}{xy}\cdot y=1.$$
故 $a=1$ 时 $f(0,1)=1$ 等于该极限，$f$ 在 $(0,1)$ 连续。
`f13`（见 `defs.lean`）按答案版补回 `/x` 定义。

形式化约定：命题直接断言
`ContinuousAt (f13 1) (0, 1)`，即选项 (C)。
-/

/-- 第 1-3 题（正确选项 C）：按答案版 $f(x,y)=\ln(1+xy)/x$（$x\ne0$）
且 $a=1$ 时，$f$ 在 $(0,1)$ 处连续。 -/
abbrev p1_3_stmt : Prop :=
  ContinuousAt (f13 1) (0, 1)

end

end awesome_exams.ma127.midterm.y2023_spring.p1_3
