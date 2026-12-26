module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p2_3

@[expose] public section

/-!
# MA127 2023 春 期中 填空题 2-3 的给定对象

题面加速度 $a(t)=(e^t,\ t,\ \sin 2t)$，初速度 $v(0)=(1,0,0)$，
初始位置为原点。积分得
$$v(t)=\left(e^t,\ \frac{t^2}{2},\ \frac{1-\cos 2t}{2}\right),\qquad
  r(t)=\left(e^t-1,\ \frac{t^3}{6},\ \frac t2-\frac{\sin 2t}{4}\right).$$
-/

/-- 第 2-3 题给定的加速度向量 $a(t)=(e^t,\ t,\ \sin 2t)$。 -/
noncomputable def a23 (t : ℝ) : Fin 3 → ℝ :=
  ![Real.exp t, t, Real.sin (2 * t)]

/-- 第 2-3 题的速度向量
$v(t)=(e^t,\ t^2/2,\ (1-\cos 2t)/2)$。 -/
noncomputable def v23 (t : ℝ) : Fin 3 → ℝ :=
  ![Real.exp t, t ^ 2 / 2, (1 - Real.cos (2 * t)) / 2]

/-- 第 2-3 题的位置向量
$r(t)=(e^t-1,\ t^3/6,\ t/2-\sin(2t)/4)$。 -/
noncomputable def r23 (t : ℝ) : Fin 3 → ℝ :=
  ![Real.exp t - 1, t ^ 3 / 6, t / 2 - Real.sin (2 * t) / 4]

end

end awesome_exams.ma127.midterm.y2023_spring.p2_3
