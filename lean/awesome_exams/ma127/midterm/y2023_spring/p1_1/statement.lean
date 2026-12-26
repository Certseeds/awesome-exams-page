module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p1_1

@[expose] public section

/-!
# MA127 2023 春 期中 选择题 1-1

原题面：平面
$$P_1:\ x+2y-z=\frac{\sqrt2}{2},\qquad
  P_2:\ x+y=-\frac{\sqrt2}{2},$$
求两平面夹角 $\theta$。
选项：(A) $\pi/2$；(B) $\pi/3$；(C) $\pi/4$；(D) $\pi/6$。

答案：**(D) $\pi/6$**。两平面法向量分别为
$\vec n_1=(1,2,-1)$、$\vec n_2=(1,1,0)$，
$$\cos\theta
 =\frac{\vec n_1\cdot\vec n_2}{|\vec n_1||\vec n_2|}
 =\frac{1+2+0}{\sqrt6\cdot\sqrt2}
 =\frac{\sqrt3}{2}=\cos\frac\pi6,$$
故 $\theta=\pi/6$。

形式化约定：
- 平面常数项 $\pm\sqrt2/2$ 不影响法向量，夹角由两法向量夹角刻画；
- 命题直接断言法向量夹角的余弦等于 $\cos(\pi/6)$
  （等价于断言夹角为 $\pi/6$，因平面夹角约定取 $[0,\pi/2]$）。
-/

/-- 第 1-1 题（正确选项 D）：两平面夹角为 $\pi/6$，
即法向量 $(1,2,-1)$ 与 $(1,1,0)$ 夹角的余弦等于 $\cos(\pi/6)$。 -/
abbrev p1_1_stmt : Prop :=
  (1 * 1 + 2 * 1 + (-1) * 0) /
      (Real.sqrt (1 ^ 2 + 2 ^ 2 + (-1) ^ 2) *
        Real.sqrt (1 ^ 2 + 1 ^ 2 + 0 ^ 2)) =
    Real.cos (Real.pi / 6)

end

end awesome_exams.ma127.midterm.y2023_spring.p1_1
