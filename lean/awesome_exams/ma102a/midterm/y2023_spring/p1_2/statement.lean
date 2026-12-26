module

public import awesome_exams.ma102a.midterm.y2023_spring.p1_2.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p1_2

@[expose] public section

/-!
# MA102a 2023 春 期中 第 1-2 题

原题面：设 $f(x, y, z)=\ln (x+y^{2}+z^{3})$，$x>0, z>0$，
求 $f(x, y, z)$ 在点 $(1,1,1)$ 处沿方向
$(\frac{\sqrt{3}}{4}, \frac{1}{2}, \frac{3}{4})$ 的方向导数。

参考结果：方向 $\mathbf{u}=(\frac{\sqrt3}{4},\frac12,\frac34)$ 模长为 $1$，
梯度 $\nabla f(1,1,1)=(\frac13,\frac23,1)$，方向导数为
$\frac{\sqrt3}{12}+\frac13+\frac34=\frac{13+\sqrt3}{12}$。

命题以射线参数函数 $g(t)=f(1+t u_1,\,1+t u_2,\,1+t u_3)$ 在 $t=0$ 处的导数
表达方向导数存在且等于 $\frac{13+\sqrt3}{12}$。
-/

/-- 第 1-2 题：$f$ 在 $(1,1,1)$ 处沿 `dirVec` 的方向导数为 $\frac{13+\sqrt3}{12}$。 -/
abbrev p1_2_stmt : Prop :=
  HasDerivAt
    (fun t : ℝ =>
      f (1 + t * dirVec.1, 1 + t * dirVec.2.1, 1 + t * dirVec.2.2))
    ((13 + Real.sqrt 3) / 12) 0

end

end awesome_exams.ma102a.midterm.y2023_spring.p1_2
