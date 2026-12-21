module

public import awesome_exams.ma127.final.y2020_spring.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p1_1

@[expose] public section

/-!
# MA127 2020 春 期末 1-1（判断题）

原题面：极坐标方程 $r=2\sin\theta$（$0\le\theta\le\pi$）表示一个圆心在
$(0,1)$、半径为 $1$ 的圆。

结论：正确（T）。

由 $x=r\cos\theta,\ y=r\sin\theta$ 得
$x^2+y^2=r^2=2r\sin\theta=2y$，即 $x^2+(y-1)^2=1$；
且 $\theta$ 在 $[0,\pi]$ 上变化时恰好描绘整个圆周。

形式化说明：
- `polarCurve1_1` 是 $r=2\sin\theta$、$\theta\in[0,\pi]$ 参数化所得点集；
- `circle1_1` 是圆 $x^2+(y-1)^2=1$；
- 命题断言这两个集合相等。
-/

/-- 第 1-1 题：极坐标方程 $r=2\sin\theta$（$0\le\theta\le\pi$）表示圆
$x^2+(y-1)^2=1$，即圆心 $(0,1)$、半径 $1$ 的圆。 -/
abbrev p1_1_stmt : Prop :=
  polarCurve1_1 = circle1_1

end

end awesome_exams.ma127.final.y2020_spring.p1_1
