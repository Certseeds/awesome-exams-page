module

public import awesome_exams.ma127.final.y2022_spring.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p2_4

@[expose] public section

/-!
# MA127 2022 春 期末 填空题 2-4

题面：设
$\mathbf F=(z+e^{\sin y})\mathbf i+(\cos z-y)\mathbf j
 +(2z+\ln(1+y^2))\mathbf k$，
$D$ 为上半球体 $0\le z\le\sqrt{a^2-x^2-y^2}$（$a\ge0$），$S=\partial D$，
则 $\displaystyle\iint_S \mathbf F\cdot\mathbf n\,d\sigma=\underline{\quad}$。

由散度定理，
$\nabla\cdot\mathbf F=0+(-1)+2=1$，
故通量等于上半球体积
$$\iiint_D 1\,dV=\frac12\cdot\frac43\pi a^3=\frac23\pi a^3.$$
-/

/-- 2-4 题：外侧通量为 $\frac{2}{3}\pi a^3$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ a : ℝ, 0 ≤ a → flux24 a = 2 * Real.pi * a ^ 3 / 3

end

end awesome_exams.ma127.final.y2022_spring.p2_4
