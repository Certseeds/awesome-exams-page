module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p2_2

@[expose] public section

/-!
# MA127 2023 春 期中 填空题 2-2

原题面：点 $S(1,1,1)$ 到平面 $x+2y+3z+4=0$ 的距离为
$\underline{\quad\quad\quad}$。

答案：$\dfrac{10}{\sqrt{14}}$。由点到平面距离公式
$$d=\frac{|1+2+3+4|}{\sqrt{1^2+2^2+3^2}}
 =\frac{10}{\sqrt{14}}.$$
本题直接断言该距离公式的值。
-/

/-- 第 2-2 题：点 $(1,1,1)$ 到平面 $x+2y+3z+4=0$ 的距离为
$10/\sqrt{14}$。 -/
abbrev p2_2_stmt : Prop :=
  |(1 : ℝ) + 2 * 1 + 3 * 1 + 4| /
      Real.sqrt ((1 : ℝ) ^ 2 + 2 ^ 2 + 3 ^ 2) = 10 / Real.sqrt 14

end

end awesome_exams.ma127.midterm.y2023_spring.p2_2
