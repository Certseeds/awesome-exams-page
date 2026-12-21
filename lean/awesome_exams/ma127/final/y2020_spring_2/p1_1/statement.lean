module

public import awesome_exams.ma127.final.y2020_spring_2.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p1_1

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）1-1（判断题）

原题面：参数曲线 $x(t)=\cos t,\ y(t)=\sin t$ 与
$x(t)=\sin t,\ y(t)=\cos t$ 是否有相同的图像。

结论为真：两条曲线都恰好描出单位圆，作为平面点集（图像的像集）相同；
参数化的方向与起点不同不影响“图像”。本命题用 `Set.range` 的集合相等
形式化“图像相同”。
-/

/-- 1-1：两参数曲线的像集相同（均为单位圆）。 -/
abbrev p1_1_stmt : Prop :=
  Set.range curve1 = Set.range curve2

end

end awesome_exams.ma127.final.y2020_spring_2.p1_1
