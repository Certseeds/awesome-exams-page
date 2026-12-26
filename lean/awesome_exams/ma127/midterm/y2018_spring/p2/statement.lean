module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p2

@[expose] public section

/-!
# MA127 2018 春 期中 第二题（填空）

原题面：设函数 $f(x,y)$ 可微，且 $f(0,0)=1$，$f_x(0,0)=2$，
$f_y(0,0)=3$。当 $x,y$ 都很小时，用 $(0,0)$ 处的标准线性近似，
$f(x,y)\approx\underline{\quad\quad\quad}$。

答案：$1+2x+3y$。

形式化约定：
- 二元可微用 `DifferentiableAt ℝ f (0,0)` 表示（$f:\mathbb R\times\mathbb R\to\mathbb R$）；
- 偏导 $f_x(0,0),f_y(0,0)$ 用 `fderiv ℝ f (0,0)` 作用在基向量 $(1,0),(0,1)$ 上表示；
- 线性近似为 $f(0,0)+f'(0,0)(x,y)$，命题断言它恒等于 $1+2x+3y$。
-/

/-- 第 2 题（填空）：对任意满足题设的可微函数 $f$，其原点处线性近似
$f(0,0)+f'(0,0)(x,y)$ 等于 $1+2x+3y$。 -/
abbrev p2_stmt : Prop :=
  ∀ f : ℝ × ℝ → ℝ,
    DifferentiableAt ℝ f (0, 0) →
    f (0, 0) = 1 →
    fderiv ℝ f (0, 0) (1, 0) = 2 →
    fderiv ℝ f (0, 0) (0, 1) = 3 →
    ∀ x y : ℝ,
      f (0, 0) + fderiv ℝ f (0, 0) (x, y) = 1 + 2 * x + 3 * y

end

end awesome_exams.ma127.midterm.y2018_spring.p2
