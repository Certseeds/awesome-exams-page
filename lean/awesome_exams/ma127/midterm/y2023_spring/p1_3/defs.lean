module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p1_3

@[expose] public section

/-!
# MA127 2023 春 期中 选择题 1-3 的给定对象

回忆版题面为
$$f(x,y)=\begin{cases}\ln(1+xy),& x\ne 0,\\ a,& x=0,\end{cases}$$
但参考答案的推导按
$$\lim_{(x,y)\to(0,1)}\frac{\ln(1+xy)}{x}
 =\lim_{(x,y)\to(0,1)}\frac{\ln(1+xy)}{xy}\cdot y=1$$
计算，即原题函数应为 $x\ne0$ 时 $\ln(1+xy)/x$。
本文件按答案版补回 `/x` 建模，并以此断言选项 (C)。

按答案版，在 $(0,1)$ 处极限为 $y\to1$ 的极限 $1$；
当 $a=1$ 时 $f(0,1)=a=1$ 与极限相等，故在 $(0,1)$ 连续。
回忆版选项文字（如关于 $(0,2)$ 的表述）可能与原题有出入，
此处只对正确选项 (C) 建模。
-/

/-- 第 1-3 题的分片函数（按答案版补回 `/x`）：
$x\ne0$ 时为 $\ln(1+xy)/x$，$x=0$ 时取值 $a$。 -/
noncomputable def f13 (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 then a else Real.log (1 + p.1 * p.2) / p.1

end

end awesome_exams.ma127.midterm.y2023_spring.p1_3
