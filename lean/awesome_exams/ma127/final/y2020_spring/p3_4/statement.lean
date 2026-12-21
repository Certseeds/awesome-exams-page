module

public import awesome_exams.ma127.final.y2020_spring.p3_4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p3_4

@[expose] public section

/-!
# MA127 2020 春 期末 3-4（填空题）

原题面：场 $\mathbf F=\nabla(xy^2z^3)$ 沿椭圆
$C:\ \mathbf r(t)=(\cos t)\mathbf i+(4\sin t)\mathbf j,\ 0\le t\le2\pi$
的环流量为 $\underline{\quad\quad\quad}$。

答案：$0$。

理由：$\mathbf F$ 是保守场（梯度场），且 $C$ 是闭曲线，故环流量为 $0$。
直接计算也可看出：沿 $C$ 有 $z=0$，
$\nabla(xy^2z^3)=(y^2z^3,\,2xyz^3,\,3xy^2z^2)=(0,0,0)$，
故被积函数恒为零，积分等于 $0$。
-/

/-- 第 3-4 题：梯度场 $\mathbf F=\nabla(xy^2z^3)$ 沿给定椭圆闭曲线的环流量为 $0$。 -/
abbrev p3_4_stmt : Prop :=
  circulation3_4 = 0

end

end awesome_exams.ma127.final.y2020_spring.p3_4
