module

public import awesome_exams.ma127.final.y2020_spring.p3_2.defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Geometry.Convex.ConvexSpace.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p3_2

@[expose] public section

/-!
# MA127 2020 春 期末 3-2（填空题）

原题面：设 $f(x,y,z)=\left(\dfrac{x}{y}\right)^{\frac{1}{z}}$，则
$df(1,1,1)=\underline{\quad\quad\quad}$。

答案：$dx - dy$。

计算：在 $(1,1,1)$ 的邻域内 $x>0,\ y>0,\ z\neq 0$，有
$$f(x,y,z)=\exp\left(\frac{1}{z}(\ln x-\ln y)\right).$$
从而在 $(1,1,1)$ 处各偏导数为
$$f_x(1,1,1)=1,\qquad f_y(1,1,1)=-1,\qquad f_z(1,1,1)=0,$$
故全微分为
$$df(1,1,1)=dx-dy.$$
-/

/-- 第 3-2 题：函数 $f(x,y,z)=(x/y)^{1/z}$ 在 $(1,1,1)$ 处可微，且其 Fréchet
全微分 $L=df(1,1,1)$ 满足对任意增量 $(dx,dy,dz)$ 有 $L(dx,dy,dz)=dx-dy$。 -/
abbrev p3_2_stmt : Prop :=
  ∃ L : (Fin 3 → ℝ) →L[ℝ] ℝ,
    HasFDerivAt f3_2 L ![1, 1, 1] ∧
      ∀ dx dy dz : ℝ, L ![dx, dy, dz] = dx - dy

end

end awesome_exams.ma127.final.y2020_spring.p3_2
