module

public import awesome_exams.ma127.midterm.y2021_spring.p1_4.defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p1_4

@[expose] public section

open MeasureTheory
open scoped Interval

/-!
# MA127 2021 春 期中 选择题 1-4

原题面：设 $f(x,y)=\varphi(x+y)+\varphi(x-y)+\int_{x-y}^{x+y}\psi(t)\,dt$，
其中 $\varphi,\psi$ 二阶可微，则
(A) $f_{xy}=f_{xx}$；(B) $f_{xy}=f_{yy}$；
(C) $f_{xx}=-f_{yy}$；(D) $f_{xx}=f_{yy}$。

答案：**(D)**。求偏导得
$$f_x=\varphi'(x+y)+\varphi'(x-y)+\psi(x+y)-\psi(x-y),$$
$$f_y=\varphi'(x+y)-\varphi'(x-y)+\psi(x+y)+\psi(x-y),$$
再求一次偏导得
$$f_{xx}=f_{yy}=\varphi''(x+y)+\varphi''(x-y)+\psi'(x+y)-\psi'(x-y).$$

形式化约定：
- `f14 φ ψ x y` 见 `defs.lean`；
- 命题以嵌套 `deriv` 表示二阶偏导
  $\partial_x(\partial_x f)=\partial_y(\partial_y f)$；
- 可微性前提用 `ContDiff ℝ 2`（二阶连续可微），足以保证积分求导与二阶偏导存在。
-/

/-- 第 1-4 题（正确选项 D）：$f(x,y)=\varphi(x+y)+\varphi(x-y)+
\int_{x-y}^{x+y}\psi(t)\,dt$ 满足 $f_{xx}=f_{yy}$。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (φ ψ : ℝ → ℝ),
    ContDiff ℝ 2 φ →
    ContDiff ℝ 2 ψ →
    ∀ x y : ℝ,
      deriv (fun s : ℝ => deriv (fun t : ℝ => f14 φ ψ t y) s) x =
        deriv (fun s : ℝ => deriv (fun t : ℝ => f14 φ ψ x t) s) y

end

end awesome_exams.ma127.midterm.y2021_spring.p1_4
