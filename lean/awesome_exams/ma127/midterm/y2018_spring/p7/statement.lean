module

public import awesome_exams.ma127.midterm.y2018_spring.p7.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p7

@[expose] public section

/-!
# MA127 2018 春 期中 第七题（链式法则）

原题面：当 $u=-1,\,v=2$ 时，若
$$w=xy+\ln z,\qquad x=\frac{v^2}{u},\quad y=u+v,\quad z=\cos u,$$
求 $\dfrac{\partial w}{\partial v}$。

答案：$-8$。链式法则给出
$$\frac{\partial w}{\partial v}
  =\frac{\partial w}{\partial x}\frac{\partial x}{\partial v}
   +\frac{\partial w}{\partial y}\frac{\partial y}{\partial v}
   +\frac{\partial w}{\partial z}\frac{\partial z}{\partial v}
  =y\cdot\frac{2v}{u}+x
  =(u+v)\frac{2v}{u}+\frac{v^2}{u};$$
在 $u=-1,v=2$ 得 $-4-4=-8$。

形式化约定：
- 代入后函数 `w7` 见 `defs.lean`；
- 固定 $u=-1$ 对 $v$ 求导，用一元 `deriv (w7 (-1)) 2 = -8` 表述。
-/

/-- 第 7 题：$\left.\dfrac{\partial w}{\partial v}\right|_{(u,v)=(-1,2)}=-8$。 -/
abbrev p7_stmt : Prop :=
  deriv (w7 (-1)) 2 = -8

end

end awesome_exams.ma127.midterm.y2018_spring.p7
