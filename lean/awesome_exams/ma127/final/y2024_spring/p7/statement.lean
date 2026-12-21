module

public import awesome_exams.ma127.final.y2024_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p7

@[expose] public section

/-!
# MA127 2024 春 期末 第七题

题面：对向量场
$$F=\left(2xyz+z^2-\frac{z}{x^2}\right)i
  +\left(x^2z-1\right)j
  +\left(x^2y+2xz+\frac1x\right)k,\qquad x>0,$$
判断 $F$ 是否保守，并计算 $\int_C F\cdot dr$，其中 $C$ 为参数曲线
$x=\cos t$、$y=\sin t$、$z=te^{t-1}$，$0\le t\le1$。

独立核算：设 $F=(F_1,F_2,F_3)$，则
$$\nabla\times F
 =\left(\frac{\partial F_3}{\partial y}-\frac{\partial F_2}{\partial z},\
   \frac{\partial F_1}{\partial z}-\frac{\partial F_3}{\partial x},\
   \frac{\partial F_2}{\partial x}-\frac{\partial F_1}{\partial y}\right)
 =(x^2-x^2,\ (2xy+2z-x^{-2})-(2xy+2z-x^{-2}),\ 2xz-2xz)=(0,0,0).$$
定义域 $x>0$ 单连通，故 $F$ 保守。取
$$\varphi(x,y,z)=x^2yz+xz^2+\frac{z}{x}-y,$$
直接验证 $\varphi_x=2xyz+z^2-\frac{z}{x^2}=F_1$、
$\varphi_y=x^2z-1=F_2$、
$\varphi_z=x^2y+2xz+\frac1x=F_3$，故 $\varphi$ 为 $F$ 的势函数。
曲线起点 $t=0$ 为 $(1,0,0)$，终点 $t=1$ 为 $(\cos1,\sin1,1)$，
由线积分基本定理
$$\int_C F\cdot dr=\varphi(\cos1,\sin1,1)-\varphi(1,0,0)
 =\cos^2(1)\sin1+\cos1+\frac1{\cos1}-\sin1
 =\cos1+\frac1{\cos1}-\sin^3 1.$$
-/

/-- 第七题：$F$ 在 $x>0$ 上存在势函数（保守），且沿给定曲线的
曲线积分等于 $\cos1+\dfrac1{\cos1}-\sin^3 1$。 -/
abbrev p7_stmt : Prop :=
  (∃ g : P3 → ℝ, IsPotential7 g) ∧
    lineIntegral7 =
      Real.cos 1 + 1 / Real.cos 1 - (Real.sin 1) ^ 3

end

end awesome_exams.ma127.final.y2024_spring.p7
