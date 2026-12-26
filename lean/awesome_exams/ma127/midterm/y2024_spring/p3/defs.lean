module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p3

@[expose] public section

/-!
# MA127 2024 春 期中 第三题的给定对象

原题面：参数曲线
$$\{x(t)=\sin t,\ y(t)=\cos^2t,\ z(t)=\cos t\},\qquad
  0\le t\le\frac{\pi}{2},$$
找其上面的一个点，使该点处曲线的切线平行于平面 $x+z=0$。

曲线切向量
$$\mathbf r'(t)=(\cos t,\ -2\cos t\sin t,\ -\sin t),$$
平面 $x+z=0$ 的法向量为 $(1,0,1)$；切线平行于平面等价于
$\mathbf r'(t)\cdot(1,0,1)=\cos t-\sin t=0$，在 $[0,\frac\pi2]$ 上解得
$t=\frac\pi4$，对应点
$$\left(\sin\frac\pi4,\ \cos^2\frac\pi4,\ \cos\frac\pi4\right)
 =\left(\frac{\sqrt2}{2},\ \frac12,\ \frac{\sqrt2}{2}\right).$$
-/

/-- 第 3 题参数曲线的位置向量
$\mathbf r(t)=(\sin t,\ \cos^2t,\ \cos t)$。 -/
noncomputable def r3 (t : ℝ) : Fin 3 → ℝ :=
  ![Real.sin t, Real.cos t ^ 2, Real.cos t]

end

end awesome_exams.ma127.midterm.y2024_spring.p3
