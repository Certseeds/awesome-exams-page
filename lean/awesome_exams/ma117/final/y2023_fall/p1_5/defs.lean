module

import Mathlib.Tactic.Linter.Header -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p1_5

@[expose] public section

/-!
# MA117 2023 秋 期末 选择题 1-5 的给定对象

本题无额外抽象对象。题面方程
$$x f''(x)+3x\bigl(f'(x)\bigr)^2=e^{-x}-1$$
在 `statement.lean` 中按**局部（点值）口径**在 $x_0$ 处陈述。

说明：若按题面字面要求该方程对一切 $x\in\mathbb R$ 成立且 $f$ 在
$\mathbb R$ 上二阶可导，则前提实际上不可满足（在 $x>0$ 上令 $u=f'$，
方程给出 $u'=(e^{-x}-1)/x-3u^2$，右端首项恒负，$u$ 先递减并最终必在有限
区间内爆破，与 $f'$ 处处有限可导矛盾）。因此不存在满足全局方程的二阶
可导函数。为保留原题在 $x_0\ne0$ 处的局部极值判别推理，命题改用局部
条件：$f$ 在 $x_0$ 的某邻域内处处可导，$f'$ 在 $x_0$ 处可导（二阶导数
存在），且方程在 $x_0$ 处作为点值等式成立。

非空性：取 $x_0=1$，$c=e^{-1}-1<0$，$f(x)=\dfrac c2(x-1)^2$，则 $f$ 处处
可导，$f'(1)=0$，$f''(1)=c$，且
$1\cdot c+3\cdot1\cdot(f'(1))^2=e^{-1}-1$，满足全部前提且 $f$ 在 $x_0=1$
处取得局部极大值。
-/

end

end awesome_exams.ma117.final.y2023_fall.p1_5
