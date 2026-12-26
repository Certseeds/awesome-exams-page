module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p7

@[expose] public section

/-!
# MA127 2018 春 期中 第七题（链式法则）的给定对象

题面：
$$w=xy+\ln z,\qquad x=\frac{v^2}{u},\quad y=u+v,\quad z=\cos u.$$
将其代入得关于 $(u,v)$ 的复合函数
$$w(u,v)=\frac{v^2}{u}(u+v)+\ln(\cos u).$$
在 $u=-1$ 处 $u\ne0$ 且 $\cos(-1)>0$，$\ln(\cos u)$ 有定义。
所求 $\partial w/\partial v$ 是固定 $u=-1$ 对 $v$ 求导。
-/

/-- 第 7 题代入后的复合函数
$w(u,v)=\frac{v^2}{u}(u+v)+\ln(\cos u)$。 -/
noncomputable def w7 (u v : ℝ) : ℝ :=
  (v ^ 2 / u) * (u + v) + Real.log (Real.cos u)

end

end awesome_exams.ma127.midterm.y2018_spring.p7
