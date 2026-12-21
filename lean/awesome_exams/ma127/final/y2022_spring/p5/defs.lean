module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p5

@[expose] public section

/-!
# MA127 2022 春 期末 第五题的给定对象

题面：在点 $P(3,2)$ 处，函数 $f(x,y)=xy+y^2$ 沿哪些方向的方向导数为零？

`dirDeriv5 p v` 定义为沿向量 $v$ 的方向导数
$\left.\frac{d}{dt}\right|_{t=0} f(p+t v)$；
方向取单位向量（满足 $v_1^2+v_2^2=1$）。
由于方向导数与梯度内积成正比，单位方向加符号相反给出同一对方向。
-/

/-- 函数 $f(x,y)=xy+y^2$。 -/
def f5 (p : ℝ × ℝ) : ℝ :=
  p.1 * p.2 + p.2 ^ 2

/-- 在点 $p$ 沿向量 $v$ 的方向导数。 -/
noncomputable def dirDeriv5 (p v : ℝ × ℝ) : ℝ :=
  deriv (fun t : ℝ => f5 (p.1 + t * v.1, p.2 + t * v.2)) 0

end

end awesome_exams.ma127.final.y2022_spring.p5
