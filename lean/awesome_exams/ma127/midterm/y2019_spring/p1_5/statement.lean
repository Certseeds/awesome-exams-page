module

public import awesome_exams.ma127.midterm.y2019_spring.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p1_5

@[expose] public section

/-!
# MA127 2019 春 期中 判断题 1-5

原题面：单位圆的曲率大于抛物线 $y=x^2$ 在原点处的曲率。

答案：**错**。单位圆曲率为 $1$；抛物线在原点由
$\kappa=|y''|/(1+y'^2)^{3/2}=2/1=2$，故 $1<2$，
原“大于”断言不成立。

形式化约定：
- 曲率按平面曲线参数公式定义在 `defs.lean` 中，
  单位圆与抛物线分别取参数化 $(\cos t,\sin t)$ 与 $(t,t^2)$；
- 命题直接取原断言（`curvCircle5 > curvParab5`）的否定。
-/

/-- 第 1-5 题（判断为假）：单位圆曲率不大于抛物线在原点处的曲率。 -/
abbrev p1_5_stmt : Prop :=
  ¬ (curvCircle5 > curvParab5)

end

end awesome_exams.ma127.midterm.y2019_spring.p1_5
