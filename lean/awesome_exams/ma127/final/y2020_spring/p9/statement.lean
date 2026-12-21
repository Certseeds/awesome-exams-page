module

public import awesome_exams.ma127.final.y2020_spring.p9.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p9

@[expose] public section

/-!
# MA127 2020 春 期末 第 9 题

原题面：计算三重积分
$\iiint_D z\sqrt{x^2+y^2+z^2}\,dV$，
其中 $D$ 由 $z=1$（上）与 $z=\sqrt{x^2+y^2}$（下）围成。

答案：$\dfrac{2\pi}{15}(2\sqrt2-1)$。

计算：柱坐标 $x=r\cos\theta,\ y=r\sin\theta$，
$0\le\theta\le2\pi$、$0\le r\le1$、$r\le z\le1$，$dV=r\,dz\,dr\,d\theta$。
$$\int_0^{2\pi}\int_0^1\int_r^1 z\sqrt{r^2+z^2}\,r\,dz\,dr\,d\theta
=\frac{2\pi}{15}(2\sqrt2-1).$$
具体地，内层积分
$\int_r^1 z\sqrt{r^2+z^2}\,dz
=\frac{(r^2+1)^{3/2}-2\sqrt2\,r^3}{3}$，
再对 $r\in[0,1]$ 积分得 $\frac{2\sqrt2-1}{15}$，乘 $2\pi$ 即得。

命题断言 `tripleIntegral9` 的精确值为 $\frac{2\pi}{15}(2\sqrt2-1)$。
-/

/-- 第 9 题：该三重积分的值为 $\dfrac{2\pi}{15}(2\sqrt2-1)$。 -/
abbrev p9_stmt : Prop :=
  tripleIntegral9 = 2 * Real.pi * (2 * Real.sqrt 2 - 1) / 15

end

end awesome_exams.ma127.final.y2020_spring.p9
