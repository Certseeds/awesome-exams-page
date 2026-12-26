module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_3

@[expose] public section

/-!
# MA127 2024 春 期中 选择题 1-3

原题面：过点 $(1,0,-1)$ 且平行于向量 $\langle 2,1,1\rangle$ 与
$\langle 1,-1,0\rangle$ 的平面方程是
(A) $x+y+3z=-2$；(B) $x+y-3z=4$；
(C) $x-y+3z=-2$；(D) $x-y-3z=4$。

答案：**(B) $x+y-3z=4$**。设平面法向量为 $(a,b,c)$，则
$$2a+b+c=0,\qquad a-b=0,$$
解得 $(a,b,c)=k(1,1,-3)$。平面过 $(1,0,-1)$ 时
$$a\cdot1+b\cdot0+c\cdot(-1)=d,$$
故 $a(x-1)+by+c(z+1)=0$，取 $k=1$ 即 $x+y-3z=4$。

形式化约定：
- 命题断言：对任意非零法向量 $(a,b,c)$ 与常数 $d$，若 $(a,b,c)$
  垂直于两个方向向量（即满足上述两个线性条件），且平面
  $ax+by+cz=d$ 过点 $(1,0,-1)$，则该平面方程与 $x+y-3z=4$ 等价；
- 这同时编码了法向量方向唯一（差非零常数倍）与平面方程的正确性。
-/

/-- 第 1-3 题（正确选项 B）：过 $(1,0,-1)$ 且平行于
$\langle2,1,1\rangle$、$\langle1,-1,0\rangle$ 的平面方程为 $x+y-3z=4$。 -/
abbrev p1_3_stmt : Prop :=
  ∀ a b c d : ℝ,
    ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
    2 * a + b + c = 0 →
    a - b = 0 →
    a * 1 + b * 0 + c * (-1) = d →
    ∀ x y z : ℝ, a * x + b * y + c * z = d ↔ x + y - 3 * z = 4

end

end awesome_exams.ma127.midterm.y2024_spring.p1_3
