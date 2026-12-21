module

public import awesome_exams.ma127.final.y2023_spring.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p2_3

@[expose] public section

/-!
# MA127 2023 春 期末 填空题 2-3

题面：曲线 $\mathbf r(t)=e^{t}\cos t\,\mathbf i+e^{t}\sin t\,\mathbf j+2\,\mathbf k$
的曲率 $k=\underline{\quad\quad\quad}$。

独立计算：
$\mathbf r'(t)=e^t(\cos t-\sin t,\ \sin t+\cos t,\ 0)$，
$|\mathbf r'(t)|=\sqrt2\,e^t$；
$\mathbf r''(t)=e^t(-2\sin t,\ 2\cos t,\ 0)$；
$\mathbf r'\times\mathbf r''=(0,0,2e^{2t})$，模为 $2e^{2t}$。
故
$$\kappa(t)=\frac{2e^{2t}}{(\sqrt2\,e^t)^3}
 =\frac{1}{\sqrt2\,e^t}.$$
-/

/-- 2-3 题：曲线在任意参数 $t$ 处的曲率为
$\dfrac{1}{\sqrt2\,e^t}$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ t : ℝ, curvature23 t = 1 / (Real.sqrt 2 * Real.exp t)

end

end awesome_exams.ma127.final.y2023_spring.p2_3
