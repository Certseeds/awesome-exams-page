module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p10

@[expose] public section

/-!
# MA127 2018 春 期中 第十题（Taylor 公式）的给定对象

题面函数 $f(x,y)=xe^y$。其偏导（各阶依次计算）为
$$f_x=e^y,\quad f_y=xe^y,\quad f_{xx}=0,\quad f_{xy}=e^y,\quad
  f_{yy}=xe^y,$$
$$f_{xxx}=0,\quad f_{xxy}=0,\quad f_{xyy}=e^y,\quad f_{yyy}=xe^y.$$
在原点取值：$f(0,0)=0$，$f_x=1$，$f_y=0$，$f_{xx}=0$，
$f_{xy}=1$，$f_{yy}=0$，$f_{xxx}=f_{xxy}=f_{yyy}=0$，$f_{xyy}=1$。

二阶与三阶 Taylor 多项式按标准公式由各阶偏导在原点值定义：
$$P_2(x,y)=f(0,0)+xf_x+yf_y
  +\frac12\bigl(x^2f_{xx}+2xyf_{xy}+y^2f_{yy}\bigr),$$
$$P_3(x,y)=P_2(x,y)
  +\frac16\bigl(x^3f_{xxx}+3x^2yf_{xxy}+3xy^2f_{xyy}+y^3f_{yyy}\bigr).$$
这里偏导函数通过切片函数的一元 `deriv` 逐层定义，保持“求导”语义。
-/

/-- 第 10 题函数 $f(x,y)=x e^y$。 -/
noncomputable def f10 (x y : ℝ) : ℝ := x * Real.exp y

/-- $f_x(x,y)$。 -/
noncomputable def fx10 (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => f10 t y) x

/-- $f_y(x,y)$。 -/
noncomputable def fy10 (x y : ℝ) : ℝ :=
  deriv (fun s : ℝ => f10 x s) y

/-- $f_{xx}(x,y)$。 -/
noncomputable def fxx10 (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => fx10 t y) x

/-- $f_{xy}(x,y)=\partial_y(\partial_x f)$。 -/
noncomputable def fxy10 (x y : ℝ) : ℝ :=
  deriv (fun s : ℝ => fx10 x s) y

/-- $f_{yy}(x,y)$。 -/
noncomputable def fyy10 (x y : ℝ) : ℝ :=
  deriv (fun s : ℝ => fy10 x s) y

/-- $f_{xxx}(x,y)$。 -/
noncomputable def fxxx10 (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => fxx10 t y) x

/-- $f_{xxy}(x,y)=\partial_y(\partial_x^2 f)$。 -/
noncomputable def fxxy10 (x y : ℝ) : ℝ :=
  deriv (fun s : ℝ => fxx10 x s) y

/-- $f_{xyy}(x,y)=\partial_y^2(\partial_x f)$。 -/
noncomputable def fxyy10 (x y : ℝ) : ℝ :=
  deriv (fun s : ℝ => fxy10 x s) y

/-- $f_{yyy}(x,y)$。 -/
noncomputable def fyyy10 (x y : ℝ) : ℝ :=
  deriv (fun s : ℝ => fyy10 x s) y

/-- 第 10 题 $f$ 在原点处的二阶 Taylor 多项式 $P_2(x,y)$。 -/
noncomputable def quad10 (x y : ℝ) : ℝ :=
  f10 0 0 + x * fx10 0 0 + y * fy10 0 0 +
    (1 / 2) * (x ^ 2 * fxx10 0 0 + 2 * x * y * fxy10 0 0 +
      y ^ 2 * fyy10 0 0)

/-- 第 10 题 $f$ 在原点处的三阶 Taylor 多项式 $P_3(x,y)$。 -/
noncomputable def cubic10 (x y : ℝ) : ℝ :=
  quad10 x y +
    (1 / 6) * (x ^ 3 * fxxx10 0 0 + 3 * x ^ 2 * y * fxxy10 0 0 +
      3 * x * y ^ 2 * fxyy10 0 0 + y ^ 3 * fyyy10 0 0)

end

end awesome_exams.ma127.midterm.y2018_spring.p10
