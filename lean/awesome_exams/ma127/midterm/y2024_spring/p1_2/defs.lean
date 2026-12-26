module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_2

@[expose] public section

/-!
# MA127 2024 春 期中 选择题 1-2 的给定对象

原题面：曲面 $x^2+y^2-z^2=1$ 是
(A) 椭圆锥面；(B) 双叶双曲面；(C) 单叶双曲面；(D) 椭圆抛物面。

答案：**(C) 单叶双曲面**。标准单叶双曲面方程
$$\frac{x^2}{a^2}+\frac{y^2}{b^2}-\frac{z^2}{c^2}=1
  \quad\Longleftrightarrow\quad
  a_0x^2+b_0y^2-c_0z^2=1,\qquad a_0,b_0,c_0>0.$$
题面方程正是 $a_0=b_0=c_0=1$ 的情形。
-/

/-- 曲面方程族 $P(x,y,z)$ 表示单叶双曲面：存在 $a,b,c>0$ 使
$P(x,y,z)\leftrightarrow ax^2+by^2-cz^2=1$。 -/
def IsHyperboloidOneSheetEquation (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    ∀ x y z : ℝ, P x y z ↔ a * x ^ 2 + b * y ^ 2 - c * z ^ 2 = 1

end

end awesome_exams.ma127.midterm.y2024_spring.p1_2
