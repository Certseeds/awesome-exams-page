module

public import awesome_exams.ma127.final.y2022_spring.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p6

@[expose] public section

/-!
# MA127 2022 春 期末 第六题

题面：计算 $\iint_D xy\,dx\,dy$，其中 $D$ 是由曲线
$x^2+y^2=2x+2y$ 围成的圆盘（提示：换元）。

令 $u=x-1$，$v=y-1$，则区域化为 $u^2+v^2\le2$，
$$\iint_D xy\,dx\,dy=\iint_{u^2+v^2\le2}(1+u)(1+v)\,du\,dv
 =\iint_{u^2+v^2\le2}1\,du\,dv=2\pi,$$
其中关于 $u,v$、$u$、$v$ 的奇函数项积分为零。
-/

/-- 第六题：该二重积分为 $2\pi$。 -/
abbrev p6_stmt : Prop :=
  integral6 = 2 * Real.pi

end

end awesome_exams.ma127.final.y2022_spring.p6
