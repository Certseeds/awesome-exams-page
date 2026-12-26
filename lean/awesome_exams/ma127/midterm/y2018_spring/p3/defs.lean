module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p3

@[expose] public section

/-!
# MA127 2018 春 期中 第三题（点到直线的距离）的给定对象

题面：点 $P=(1,1,5)$，直线
$$L:\ x=1+t,\quad y=3-t,\quad z=2t.$$
点 $L(t)$ 与 $P$ 的差为 $(t,\,2-t,\,2t-5)$，故欧氏距离为
$$d(t)=\sqrt{t^2+(2-t)^2+(2t-5)^2}
      =\sqrt{6t^2-24t+29}=\sqrt{6(t-2)^2+5}.$$
最小值在 $t=2$（即 $L(2)=(3,1,4)$）处取得，等于 $\sqrt5$。
-/

/-- 点 $P=(1,1,5)$ 到直线 $L(t)=(1+t,3-t,2t)$ 上参数为 $t$ 的点的距离
$d(t)=\sqrt{t^2+(2-t)^2+(2t-5)^2}$。 -/
noncomputable def dist3 (t : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 + (2 - t) ^ 2 + (2 * t - 5) ^ 2)

end

end awesome_exams.ma127.midterm.y2018_spring.p3
