module

public import awesome_exams.ma127.final.y2024_spring.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p8

@[expose] public section

/-!
# MA127 2024 春 期末 第八题

题面：向量场
$$F=\left(x+e^{yz}\right)i+\left(2y-\ln(1+x^2)\right)j
  -\left(z+\frac{1-x}{1+y^2}\right)k$$
定义在由曲面 $y=x^2+4z^2$ 与 $y=36-3x^2-5z^2$ 围成的闭区域 $D$ 上，
计算 $F$ 穿过 $D$ 边界的外侧通量。

独立核算：首先
$$\nabla\cdot F
 =1+2+(-1)=2.$$
两曲面交线满足
$$x^2+4z^2=36-3x^2-5z^2\iff 4x^2+9z^2=36.$$
在投影区域 $\Omega=\{4x^2+9z^2\le36\}$ 上，$y$ 从 $x^2+4z^2$
到 $36-3x^2-5z^2$，高度为 $36-4x^2-9z^2$。
令 $x=3r\cos\theta$、$z=2r\sin\theta$（$0\le r\le1$、$0\le\theta\le2\pi$），
雅可比为 $6r$，则
$$\operatorname{Vol}(D)
 =\int_0^{2\pi}\int_0^1 36(1-r^2)\,6r\,dr\,d\theta
 =216\cdot2\pi\cdot\frac14=108\pi.$$
由散度定理，外侧通量为
$$\iint_{\partial D}F\cdot n\,dS
 =\iiint_D\operatorname{div}F\,dV
 =2\operatorname{Vol}(D)=216\pi.$$
-/

/-- 第八题：$F$ 穿过 $D$ 边界的真实外向曲面积分通量与散度体积分均等于 $216\pi$。 -/
abbrev p8_stmt : Prop :=
  boundaryFlux8 = 216 * Real.pi ∧ (∫ p in region8, divF8 p) = 216 * Real.pi

end

end awesome_exams.ma127.final.y2024_spring.p8
