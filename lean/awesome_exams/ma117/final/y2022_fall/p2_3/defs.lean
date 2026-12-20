module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p2_3

@[expose] public section

/-!
# MA117 2022 秋 期末 第 2-3 题（填空题）的给定对象

原题面：用 Euler 法求微分方程 $y'=1+xy$，$y(0)=1$ 的近似解，
取 $dx=0.5$，从 $x_0=0,y_0=1$ 出发，则 $y_2=\underline{\quad\quad\quad}$。

Euler 递推：$x_{n+1}=x_n+h,\ y_{n+1}=y_n+h\,f(x_n,y_n)$，
其中 $f(x,y)=1+xy,\ h=\frac12$。
- 第一步：$x_1=\frac12$，
  $y_1=y_0+h f(0,1)=1+\frac12(1+0)=1+\frac12=\frac32$；
- 第二步：
  $f(x_1,y_1)=1+\frac12\cdot\frac32=1+\frac34=\frac74$，
  $x_2=1$，
  $y_2=\frac32+\frac12\cdot\frac74=\frac32+\frac78
      =\frac{12}{8}+\frac78=\frac{19}{8}=2.375$。

答案：$y_2=\dfrac{19}{8}$。
-/

/-- Euler 法的右端函数 $f(x,y)=1+xy$。 -/
def f2_3 (x y : ℝ) : ℝ := 1 + x * y

/-- Euler 法一步递推（步长 $h$）：$(x,y)\mapsto(x+h,\ y+h f(x,y))$。 -/
def eulerStep2_3 (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + h, p.2 + h * f2_3 p.1 p.2)

end

end awesome_exams.ma117.final.y2022_fall.p2_3
