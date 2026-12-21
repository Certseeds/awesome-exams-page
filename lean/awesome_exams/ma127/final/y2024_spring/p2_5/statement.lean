module

public import awesome_exams.ma127.final.y2024_spring.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p2_5

@[expose] public section

/-!
# MA127 2024 春 期末 填空题 2-5

题面：设 $C$ 为逆时针方向的圆 $x^2+y^2=1$，则
$\oint_C y\,dx+e^{\cos x}\,dy=\underline{\quad\quad\quad}$。

独立核算：取 $P=y$、$Q=e^{\cos x}$，由 Green 公式
$$\oint_C P\,dx+Q\,dy
 =\iint_{x^2+y^2\le1}\left(\frac{\partial Q}{\partial x}
   -\frac{\partial P}{\partial y}\right)dx\,dy
 =\iint_{x^2+y^2\le1}\left(-\sin x\,e^{\cos x}-1\right)dx\,dy.$$
其中 $-\sin x\,e^{\cos x}$ 关于 $x$ 为奇函数，在单位圆盘上积分为 $0$，
而 $\iint_{x^2+y^2\le1}1\,dx\,dy=\pi$，故积分为 $-\pi$。
（直接参数化也可得：$-\int_0^{2\pi}\sin^2\theta\,d\theta
 +\int_0^{2\pi}e^{\cos(\cos\theta)}\cos\theta\,d\theta=-\pi$，
 后一项因 $\theta\mapsto\theta+\pi$ 的反对称性为零。）
-/

/-- 2-5 题：该曲线积分等于 $-\pi$。 -/
abbrev p2_5_stmt : Prop :=
  lineIntegral25 = -Real.pi

end

end awesome_exams.ma127.final.y2024_spring.p2_5
