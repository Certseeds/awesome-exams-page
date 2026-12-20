module

public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p1_1

@[expose] public section

/-!
# MA117 2022 秋 期末 第 1-1 题（选择题）的给定对象

原题面：若 $f(x)=\dfrac{ax+b}{x^2-1}$ 在 $x=3$ 处取得极值 $1$，则
(A) $a=3, b=-1$，(B) $a=4, b=-4$，(C) $a=5, b=-7$，
(D) $a=6, b=-10$。

独立求解：
- 由 $f(3)=1$ 得 $\frac{3a+b}{9-1}=1$，即 $3a+b=8$；
- 求导得
  $$f'(x)=\frac{a(x^2-1)-(ax+b)\cdot 2x}{(x^2-1)^2}
    =\frac{-ax^2-2bx-a}{(x^2-1)^2}.$$
  极值点（可导点）必满足 $f'(3)=0$，即 $-9a-6b-a=0$，也就是 $5a+3b=0$；
- 联立解得 $a=6, b=-10$，对应选项 (D)。

充分性验证：当 $a=6, b=-10$ 时，$f(3)=1$，且对一切 $x>1$ 有
$$1-f(x)=1-\frac{6x-10}{x^2-1}=\frac{(x-3)^2}{x^2-1}\ge0,$$
故 $x=3$ 确为局部极大值点，极大值为 $1$。
-/

/-- 第 1-1 题带参数的函数 $f_{a,b}(x)=\dfrac{ax+b}{x^2-1}$。 -/
noncomputable def f1_1 (a b x : ℝ) : ℝ := (a * x + b) / (x ^ 2 - 1)

/-- “$f_{a,b}$ 在 $x=3$ 处取得极值 $1$”：$f_{a,b}(3)=1$ 且 $3$ 为局部极值点。 -/
def HasLocalExtremeOfOneAt1_1 (a b : ℝ) : Prop :=
  f1_1 a b 3 = 1 ∧ IsLocalExtr (f1_1 a b) 3

end

end awesome_exams.ma117.final.y2022_fall.p1_1
