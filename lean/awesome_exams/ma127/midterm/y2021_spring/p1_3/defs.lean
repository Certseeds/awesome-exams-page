module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p1_3

@[expose] public section

/-!
# MA127 2021 春 期中 选择题 1-3 的给定对象

题面二次曲面 $2x^2+y^2=z^2$。标准椭圆锥面方程为
$$\frac{x^2}{a^2}+\frac{y^2}{b^2}=\frac{z^2}{c^2}
\quad\Longleftrightarrow\quad
a x^2+b y^2=c z^2,$$
其中 $a,b,c>0$（这里参数记法与题面无关，仅用于刻画方程类型）。
-/

/-- 曲面方程族 $P(x,y,z)$ 表示椭圆锥面：存在 $a,b,c>0$ 使
$P(x,y,z)\leftrightarrow a x^2+b y^2=c z^2$。 -/
def IsEllipticConeEquation (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    ∀ x y z : ℝ, P x y z ↔ a * x ^ 2 + b * y ^ 2 = c * z ^ 2

end

end awesome_exams.ma127.midterm.y2021_spring.p1_3
