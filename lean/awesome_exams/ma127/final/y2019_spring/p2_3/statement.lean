module

public import awesome_exams.ma127.final.y2019_spring.p2_3.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p2_3

@[expose] public section

/-!
# MA127 2019 春 期末 选择题 2-3

原题面：设
$$f(x,y)=\begin{cases}
\dfrac{2xy}{\sqrt{x^2+y^2}},&(x,y)\ne(0,0),\\
0,&(x,y)=(0,0).
\end{cases}$$
下列哪个命题正确？
- (A) $f$ 在 $(0,0)$ 不连续；
- (B) $f$ 在 $(0,0)$ 连续，但偏导数 $f_x,f_y$ 在 $(0,0)$ 不存在；
- (C) 两个偏导数处处存在且在 $(0,0)$ 连续；
- (D) $f$ 在 $(0,0)$ 不可微。

答案：**(D)**。

分析：$|f(x,y)|\le\sqrt2\,|xy|/\sqrt{x^2+y^2}\le\sqrt2\,|x|$（或极坐标
$f=r\sin2\theta$）故连续；$f_x(0,0)=f_y(0,0)=0$；但
$\dfrac{f(h,k)-f(0,0)-0}{\sqrt{h^2+k^2}}
 =\dfrac{2hk}{h^2+k^2}$ 沿不同方向极限不同（如 $h=k$ 时为 $1$，
$h=-k$ 时为 $-1$），因此不可微。同时 $x\ne0$ 时
$f_x(x,y)=2y^3/(x^2+y^2)^{3/2}$ 在原点附近不连续。

形式化约定：
- 函数 `f2_3` 定义在 `defs.lean`；
- 命题断言正确选项 (D)（在 $(0,0)$ 不可微），同时断言在 $(0,0)$ 连续（排除 A）
  且两坐标方向偏导在 $(0,0)$ 均存在且为 $0$（排除 B）；不可微本身亦排除 (C)。
-/

/-- 第 2-3 题（正确选项 D，并排除 A/B）：$f$ 在 $(0,0)$ 不可微，但在 $(0,0)$ 连续且两个
偏导数在 $(0,0)$ 均存在且为 $0$。 -/
abbrev p2_3_stmt : Prop :=
  ¬ DifferentiableAt ℝ (fun p : ℝ × ℝ => f2_3 p.1 p.2) ((0 : ℝ), (0 : ℝ)) ∧
  ContinuousAt (fun p : ℝ × ℝ => f2_3 p.1 p.2) ((0 : ℝ), (0 : ℝ)) ∧
  HasDerivAt (fun x : ℝ => f2_3 x 0) 0 0 ∧
  HasDerivAt (fun y : ℝ => f2_3 0 y) 0 0

end

end awesome_exams.ma127.final.y2019_spring.p2_3
