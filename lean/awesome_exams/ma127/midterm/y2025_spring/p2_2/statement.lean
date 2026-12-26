module

public import awesome_exams.ma127.midterm.y2025_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p2_2

@[expose] public section

/-!
# MA127 2025 春 期中 填空题 2-2

原题面：设 $a>0$ 为常数，定义
$$f(x,y)=\begin{cases}
\dfrac{\sqrt{a+2x^2y^2}-1}{x^2+y^2}, & (x,y)\ne(0,0),\\
0, & (x,y)=(0,0).
\end{cases}$$
若函数在 $(0,0)$ 处连续，则 $a=\underline{\quad\quad\quad}$。

答案：$a=1$（无答案文件，主代理演算核定）。
$a=1$ 时极限为 $0=f(0,0)$；$a\ne1$ 时沿 $y=0$ 的极限为
$\pm\infty$，故不连续，只能是 $a=1$。

形式化约定：
- `f22` 见 `defs.lean`；
- 命题断言对任意 $a>0$，若 `ContinuousAt (f22 a) (0,0)`，则 $a=1$。
-/

/-- 第 2-2 题：若分片函数 $f_a(x,y)$ 在 $(0,0)$ 处连续，则 $a=1$。 -/
abbrev p2_2_stmt : Prop :=
  ∀ a : ℝ, 0 < a → ContinuousAt (f22 a) ((0 : ℝ), (0 : ℝ)) → a = 1

end

end awesome_exams.ma127.midterm.y2025_spring.p2_2
