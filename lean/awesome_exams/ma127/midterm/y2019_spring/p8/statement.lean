module

public import awesome_exams.ma127.midterm.y2019_spring.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p8

@[expose] public section

/-!
# MA127 2019 春 期中 第八题（二元函数连续性）

原题面：判断函数
$$f(x,y)=\begin{cases}
  \dfrac{\sin(x^3+y^2)}{x^2+y^2}, & (x,y)\ne(0,0),\\
  0, & (x,y)=(0,0)
\end{cases}$$
在 $(0,0)$ 处是否连续，并说明理由。

**原答案有误。** 参考答案断言 $f$ 在原点连续，其论证写成
$\left|\frac{x^3+y^2}{x^2+y^2}\right|\le|x|+|y|$，
但该不等式在 $x=0$ 时给出 $1\le|y|$，当 $y\to0$ 不成立；
沿 $x=0$ 有 $f(0,y)=\dfrac{\sin(y^2)}{y^2}\to1$，
沿 $y=0$ 有 $f(x,0)=\dfrac{\sin(x^3)}{x^2}\to0$，
两条路径极限不同，且 $f(0,0)=0$，故 $f$ 在 $(0,0)$ **不连续**。

形式化约定：函数见 `defs.lean` 中的 `f8`；
命题按数学真值断言其在原点不连续（`¬ ContinuousAt f8 (0,0)`），
不取原答案的错误结论。
-/

/-- 第 8 题（原答案有误）：$f8$ 在 $(0,0)$ 处不连续。 -/
abbrev p8_stmt : Prop :=
  ¬ ContinuousAt f8 (0, 0)

end

end awesome_exams.ma127.midterm.y2019_spring.p8
