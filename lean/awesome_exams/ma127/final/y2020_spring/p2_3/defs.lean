module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p2_3

@[expose] public section

/-!
# MA127 2020 春 期末 2-3 的给定对象

原题面：若 $f(x,y)=3x+4y-ax^2-2ay^2-2bxy$ 只有局部极大值，
则 (A) $2a^2>b^2$ 且 $a<0$；(B) $2a^2>b^2$ 且 $a>0$；
(C) $2a^2<b^2$ 且 $a<0$；(D) $2a^2<b^2$ 且 $a>0$。
-/

/-- 题设二元二次函数 $f(x,y)=3x+4y-ax^2-2ay^2-2bxy$。 -/
def f2_3 (a b x y : ℝ) : ℝ :=
  3 * x + 4 * y - a * x ^ 2 - 2 * a * y ^ 2 - 2 * b * x * y

/-- 将 $f2_3$ 视为 $\mathbb R^2\to\mathbb R$ 的函数。 -/
def planeFunc2_3 (a b : ℝ) : ℝ × ℝ → ℝ :=
  fun p => f2_3 a b p.1 p.2

end

end awesome_exams.ma127.final.y2020_spring.p2_3
