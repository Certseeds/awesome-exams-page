module

public import awesome_exams.ma127.midterm.y2021_spring.p5.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p5

@[expose] public section

/-!
# MA127 2021 春 期中 第五题

原题面：设
$$f(x,y)=\begin{cases}
y\sin\dfrac{1}{x^2+y^2}, & (x,y)\ne(0,0),\\
0, & (x,y)=(0,0).
\end{cases}$$
- 5-1：$f(x,y)$ 在 $(0,0)$ 处是否连续？
- 5-2：求 $f_x(0,0)$、$f_y(0,0)$（若存在）。

答案：
- 5-1：**连续**。由 $|\sin(1/(x^2+y^2))|\le1$ 得
  $|f(x,y)|\le|y|\to0=f(0,0)$；
- 5-2：$f_x(0,0)=0$（沿 $x$ 轴切片恒为 $0$）；
  $f_y(0,0)$ 不存在，因为差商
  $\frac{f(0,h)-f(0,0)}{h}=\sin(1/h^2)$ 无极限。

形式化约定：
- `f5` 见 `defs.lean`；
- 5-1 直接用 `ContinuousAt f5 (0,0)`；
- 5-2 用坐标切片在 $0$ 处的可微性/导数表示存在性与值：
  $x$ 切片可微且导数为 $0$，$y$ 切片在 $0$ 处不可微
  （等价于 $f_y(0,0)$ 不存在）。
-/

/-- 第 5-1 题：$f$ 在 $(0,0)$ 处连续。 -/
abbrev p5_1_stmt : Prop :=
  ContinuousAt f5 (0, 0)

/-- 第 5-2 题：$f_x(0,0)=0$ 存在，而 $f_y(0,0)$ 不存在。 -/
abbrev p5_2_stmt : Prop :=
  DifferentiableAt ℝ (fun t : ℝ => f5 (t, 0)) 0 ∧
    deriv (fun t : ℝ => f5 (t, 0)) 0 = 0 ∧
    ¬ DifferentiableAt ℝ (fun s : ℝ => f5 (0, s)) 0

end

end awesome_exams.ma127.midterm.y2021_spring.p5
