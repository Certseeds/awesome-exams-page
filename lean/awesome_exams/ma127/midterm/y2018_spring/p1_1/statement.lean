module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_1

@[expose] public section

/-!
# MA127 2018 春 期中 判断题 1-1

原题面：若 $f_x(x,y)$ 与 $f_y(x,y)$ 在 $(x_0,y_0)$ 处都存在，
则 $f(x,y)$ 在 $(x_0,y_0)$ 处连续。

答案：**错**。偏导数存在不蕴含连续：取
$$f(x,y)=\begin{cases}\dfrac{xy}{x^2+y^2},&(x,y)\ne(0,0),\\ 0,&(x,y)=(0,0),\end{cases}$$
在原点两个一阶偏导均存在（都等于 $0$），但沿 $y=x$ 有 $f\equiv \frac12$，
沿 $y=0$ 有 $f\equiv 0$，故 $f$ 在原点不连续。

形式化约定：
- 二元函数的偏导数存在用一元切片函数的 `DifferentiableAt` 表述；
- 命题取原全称断言的否定，即存在函数与点满足两偏导存在而不连续。
-/

/-- 第 1-1 题（判断为假）：存在二元函数 $f$ 与点 $(x_0,y_0)$，
使 $f_x,f_y$ 在该点存在而 $f$ 在该点不连续。 -/
abbrev p1_1_stmt : Prop :=
  ¬ (∀ (f : ℝ × ℝ → ℝ) (x₀ y₀ : ℝ),
      DifferentiableAt ℝ (fun t : ℝ => f (t, y₀)) x₀ →
      DifferentiableAt ℝ (fun s : ℝ => f (x₀, s)) y₀ →
      ContinuousAt f (x₀, y₀))

end

end awesome_exams.ma127.midterm.y2018_spring.p1_1
