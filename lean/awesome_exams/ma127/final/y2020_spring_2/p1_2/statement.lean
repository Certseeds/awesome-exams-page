module

public import awesome_exams.ma127.final.y2020_spring_2.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p1_2

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）1-2（判断题）

原题面：若 $x(t)=f(t)$、$y(t)=g(t)$ 二阶可导，则
$\frac{d^{2}x}{dx^{2}}=\frac{d^{2}y(t)/dt^{2}}{d^{2}g(t)/dt^{2}}$。

题面公式有笔误（左端应为 $\frac{d^{2}y}{dx^{2}}$，右端分母应为
$\frac{d^{2}x}{dt^{2}}$），且修正后作为全称断言仍然为假：例如取
$x(t)=t^{2},\ y(t)=t^{3},\ t=1$，在题设条件下
$\frac{d^{2}y}{dx^{2}}=\frac34$，而
$\frac{y''(1)}{x''(1)}=\frac62=3$，两者不等。

故本命题形式化该全称断言的否定 `¬ claim1_2`（等价于存在反例），
结论为真且非空。
-/

/-- 1-2（判断题，结论为假）：所述参数曲线二阶导数公式不普遍成立。 -/
abbrev p1_2_stmt : Prop :=
  ¬ claim1_2

end

end awesome_exams.ma127.final.y2020_spring_2.p1_2
