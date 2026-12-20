module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p2_4

@[expose] public section

/-!
# MA117 2022 秋 期末 第 2-4 题（填空题）的给定对象

原题面：若 $f(x)=\arctan\dfrac{1+x}{1-x}$，则 $f'(0)=$
$\underline{\quad\quad\quad}$。

计算：令 $u(x)=\dfrac{1+x}{1-x}$，则
$$u'(x)=\frac{(1-x)+(1+x)}{(1-x)^2}=\frac{2}{(1-x)^2},\qquad u(0)=1,\quad u'(0)=2.$$
由链式法则
$$f'(0)=\frac{u'(0)}{1+u(0)^2}=\frac{2}{1+1}=1.$$
（在 $|x|<1$ 上也可写 $f(x)=\frac\pi4+\arctan x$，同样得 $f'(0)=1$。）

答案：1。
-/

/-- 第 2-4 题的函数 $f(x)=\arctan\dfrac{1+x}{1-x}$。 -/
noncomputable def f2_4 (x : ℝ) : ℝ :=
  Real.arctan ((1 + x) / (1 - x))

end

end awesome_exams.ma117.final.y2022_fall.p2_4
