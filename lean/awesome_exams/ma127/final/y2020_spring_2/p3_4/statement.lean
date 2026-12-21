module

public import awesome_exams.ma127.final.y2020_spring_2.p3_4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p3_4

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）3-4（填空题）

原题面：闭合路径 $C$ 由三条曲线组成：
$$C_1:r(t)=(\cos t)\,i+(\sin t)\,j+t\,k,\quad 0\le t\le\frac\pi2,$$
$$C_2:r(t)=i+\frac\pi2(1-t)\,k,\quad 0\le t\le1,$$
$$C_3:r(t)=t\,i+(1-t)\,j,\quad 0\le t\le1,$$
求 $F=2x\,i+2z\,j+2y\,k$ 沿 $C$（按参数增加方向）的环量。

$C_2$ 的笔误与修订口径见 `defs.lean`。沿三段分别计算：
- $C_1$：$\int_0^{\pi/2}(-2\sin t\cos t+2t\cos t+2\sin t)\,dt=\pi-1$；
- $C_2$：$\int_0^1 2\cdot(-\frac\pi2)\,dt=-\pi$；
- $C_3$：$\int_0^1 2t\,dt=1$。

总环量为 $(\pi-1)-\pi+1=0$。也可由 $\nabla\times F=0$ 直接得出。

本命题断言三段曲线积分之和等于 $0$。
-/

/-- 3-4：$F$ 沿闭合路径 $C$ 的环量为 $0$。 -/
abbrev p3_4_stmt : Prop :=
  lineIntegral3_4 curve1_4 0 (Real.pi / 2) +
    lineIntegral3_4 curve2_4 0 1 +
    lineIntegral3_4 curve3_4 0 1 = 0

end

end awesome_exams.ma127.final.y2020_spring_2.p3_4
