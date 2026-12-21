module

public import awesome_exams.ma127.final.y2020_spring.p10.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p10

open MeasureTheory

@[expose] public section

/-!
# MA127 2020 春 期末 第 10 题

原题面：计算曲线积分
$\int_L \sin2x\,dx+2(x^2-1)y\,dy$，
其中 $L$ 为曲线 $y=\sin x$，从 $(0,0)$ 到 $(\pi,0)$。

答案：$-\dfrac{\pi^2}{2}$。

计算：以 $x$ 为参数，$y=\sin x$，$dy=\cos x\,dx$，$x\in[0,\pi]$：
$$\int_0^\pi\left(\sin2x+2(x^2-1)\sin x\cos x\right)dx
=\int_0^\pi x^2\sin2x\,dx=-\frac{\pi^2}{2}.$$
（其中被积函数里的 $+\sin2x$ 与 $-2\sin x\cos x=-\sin2x$ 逐点抵消，
直接得到 $x^2\sin2x$。）

命题断言 `lineIntegral10` 的值等于 $-\pi^2/2$。
-/

/-- 第 10 题：该曲线积分等于 $-\dfrac{\pi^2}{2}$。 -/
abbrev p10_stmt : Prop :=
  lineIntegral10 = -(Real.pi ^ 2 / 2)

end

end awesome_exams.ma127.final.y2020_spring.p10
