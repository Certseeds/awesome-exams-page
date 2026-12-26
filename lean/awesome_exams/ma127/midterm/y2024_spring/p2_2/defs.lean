module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p2_2

@[expose] public section

/-!
# MA127 2024 春 期中 填空题 2-2 的给定对象

原题面：点 $(3,2,1)$ 到直线
$$x=1+t,\qquad y=2+2t,\qquad z=3-2t$$
的距离为 $\underline{\quad\quad\quad}$。

直线上参数为 $t$ 的点 $L(t)=(1+t,2+2t,3-2t)$ 与 $P=(3,2,1)$ 的差为
$$L(t)-P=(t-2,\ 2t,\ 2-2t),$$
距离平方
$$(t-2)^2+(2t)^2+(2-2t)^2=9t^2-12t+8
  =9\left(t-\frac23\right)^2+4,$$
最小值在 $t=\frac23$ 处取得，最小距离为 $2$。
-/

/-- 点 $P=(3,2,1)$ 到直线 $L(t)=(1+t,2+2t,3-2t)$ 上参数为 $t$ 的点的
欧氏距离 $d(t)=\sqrt{(t-2)^2+(2t)^2+(2-2t)^2}$。 -/
noncomputable def dist22 (t : ℝ) : ℝ :=
  Real.sqrt ((t - 2) ^ 2 + (2 * t) ^ 2 + (2 - 2 * t) ^ 2)

end

end awesome_exams.ma127.midterm.y2024_spring.p2_2
