module

public import awesome_exams.ma127.midterm.y2018_spring.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p5

@[expose] public section

/-!
# MA127 2018 春 期中 第五题（螺旋线的法向量与曲率）

原题面：求螺旋线
$$\mathbf r(t)=(a\cos t)\,\mathbf i+(a\sin t)\,\mathbf j+(bt)\,\mathbf k,
\quad a,b\ge 0,\quad a^2+b^2\ne 0$$
的曲率与法向量。

答案：
$$\kappa=\frac{a}{a^2+b^2},\qquad
  \mathbf N=(-\cos t,\,-\sin t,\,0)\quad(a>0).$$

推导：$\mathbf r'=(-a\sin t,a\cos t,b)$，$\mathbf r''=(-a\cos t,-a\sin t,0)$，
$\|\mathbf r'\|=\sqrt{a^2+b^2}$，
$\mathbf r'\times\mathbf r''=(ab\sin t,-ab\cos t,a^2)$，
故 $\|\mathbf r'\times\mathbf r''\|=a\sqrt{a^2+b^2}$，
$\kappa=\dfrac{a\sqrt{a^2+b^2}}{(a^2+b^2)^{3/2}}=\dfrac{a}{a^2+b^2}$。
单位法向量 $N=T'/|T'|=\mathbf r''/|\mathbf r''|$（$a>0$ 时
$|\mathbf r''|=a$），即 $(-\cos t,-\sin t,0)$。

形式化约定：
- 速度、加速度、曲率与法向量定义见 `defs.lean`；
- 当 $a=0$ 时螺旋线退化为直线，曲率公式仍给出 $0$，但法向量无定义，
  故法向量等式仅在 $0<a$ 条件下断言。
-/

/-- 第 5 题：螺旋线曲率为 $\frac{a}{a^2+b^2}$，
且当 $a>0$ 时单位法向量为 $(-\cos t,-\sin t,0)$。 -/
abbrev p5_stmt : Prop :=
  ∀ a b t : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 ≠ 0 →
    curvature5 a b t = a / (a ^ 2 + b ^ 2) ∧
      (0 < a → normal5 a b t = ![-(Real.cos t), -(Real.sin t), 0])

end

end awesome_exams.ma127.midterm.y2018_spring.p5
