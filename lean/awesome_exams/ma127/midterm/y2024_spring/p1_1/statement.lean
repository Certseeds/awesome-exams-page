module

public import awesome_exams.ma127.midterm.y2024_spring.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_1

@[expose] public section

/-!
# MA127 2024 春 期中 选择题 1-1

原题面（回忆版）：考点为点 $(x_0,y_0,z_0)$ 到平面 $Ax+By+Cz=D$ 的距离。

答案：$\dfrac{|Ax_0+By_0+Cz_0-D|}{\sqrt{A^2+B^2+C^2}}$
（$A,B,C$ 不全为零）。
由 Cauchy–Schwarz 不等式，
$$\left|A(x-x_0)+B(y-y_0)+C(z-z_0)\right|
  \le\sqrt{A^2+B^2+C^2}\,\sqrt{(x-x_0)^2+(y-y_0)^2+(z-z_0)^2},$$
对平面上的点 $A(x-x_0)+B(y-y_0)+C(z-z_0)=D-(Ax_0+By_0+Cz_0)$，
给出距离下界；取正交投影点
$Q=P+\frac{D-(Ax_0+By_0+Cz_0)}{A^2+B^2+C^2}(A,B,C)$ 达到该下界。

形式化约定：
- `euclidNorm11`,`distToPlane11` 见 `defs.lean`；
- 命题断言对任意不全为零的 $(A,B,C)$，距离集合的最小元
  （`IsLeast`，即最小值可达且为下界）为上述公式。
-/

/-- 第 1-1 题：点 $(x_0,y_0,z_0)$ 到平面 $Ax+By+Cz=D$
（$A,B,C$ 不全为零）的距离为
$\dfrac{|Ax_0+By_0+Cz_0-D|}{\sqrt{A^2+B^2+C^2}}$。 -/
abbrev p1_1_stmt : Prop :=
  ∀ A B C D x0 y0 z0 : ℝ, ¬ (A = 0 ∧ B = 0 ∧ C = 0) →
    IsLeast (distToPlane11 A B C D x0 y0 z0)
      (|A * x0 + B * y0 + C * z0 - D| / Real.sqrt (A ^ 2 + B ^ 2 + C ^ 2))

end

end awesome_exams.ma127.midterm.y2024_spring.p1_1
