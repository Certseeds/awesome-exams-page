module

public import awesome_exams.ma127.final.y2025_spring.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p2_3

@[expose] public section

/-!
# MA127 2025 春 期末 填空题 2-3

题面：函数 $f(x,y,z)=x^2e^y+\cos(y^2+z^2)$ 在点 $(1,0,0)$ 处的
最大方向导数是 $\underline{\quad\quad\quad}$。

独立核算：
$$f_x=2xe^y,\qquad
  f_y=x^2e^y-2y\sin(y^2+z^2),\qquad
  f_z=-2z\sin(y^2+z^2),$$
在 $(1,0,0)$ 处 $\nabla f=(2,1,0)$。最大方向导数等于梯度范数
$$\|\nabla f(1,0,0)\|=\sqrt{2^2+1^2+0^2}=\sqrt5,$$
在单位方向 $u=(2,1,0)/\sqrt5$ 处取得。
-/

/-- 2-3 题：在 $(1,0,0)$ 处的最大方向导数为 $\sqrt5$。 -/
abbrev p2_3_stmt : Prop :=
  MaxDirectionalDerivative23 (Real.sqrt 5)

end

end awesome_exams.ma127.final.y2025_spring.p2_3
