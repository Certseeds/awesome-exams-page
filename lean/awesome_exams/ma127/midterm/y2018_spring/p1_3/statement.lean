module

public import awesome_exams.ma127.midterm.y2018_spring.p1_3.defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_3

@[expose] public section

/-!
# MA127 2018 春 期中 判断题 1-3

原题面：对 1-2 题中的 $f(x,y)$，$f_x(0,0)$ 与 $f_y(0,0)$ 均存在。

答案：**对**。沿 $x$ 轴 $f(t,0)\equiv 0$，故
$$f_x(0,0)=\lim_{t\to0}\frac{f(t,0)-f(0,0)}{t}=0;$$
沿 $y$ 轴 $f(0,s)\equiv 0$，同理 $f_y(0,0)=0$。两偏导均存在。

形式化约定：偏导数存在用切片函数在 $0$ 处的 `DifferentiableAt` 表述；
函数见 `defs.lean` 中的 `f12`。
-/

/-- 第 1-3 题（判断为真）：$f12$ 在 $(0,0)$ 处的两个一阶偏导数都存在。 -/
abbrev p1_3_stmt : Prop :=
  DifferentiableAt ℝ (fun t : ℝ => f12 (t, 0)) 0 ∧
    DifferentiableAt ℝ (fun s : ℝ => f12 (0, s)) 0

end

end awesome_exams.ma127.midterm.y2018_spring.p1_3
