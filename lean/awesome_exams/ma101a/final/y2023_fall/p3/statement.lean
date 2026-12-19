module

public import awesome_exams.ma101a.final.y2023_fall.p3.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p3

open MeasureTheory Filter
open scoped Topology Interval

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 3 题（本题满分 15 分）

原题面：

- 3-1：设 $x,y$ 满足 $x^3+y^3-3axy=0$（$a>0$ 是常数），求 $\frac{dy}{dx}$；
- 3-2：设 $f(x)=\int_x^{x+1}\ln(1+t^2)\,dt$，求 $f'(x)$。

形式化约定：

- 3-1：把 $y=y(x)$ 看作 $\mathbb{R}\to\mathbb{R}$ 的可微函数，`rel` 表示方程。
  命题要求：对任意 $a>0$、满足在 $x$ 的某个邻域内 $\mathrm{rel}(a,t,y(t))$ 且在 $x$ 处可微
  （导数 `dy`）的 $y$，若 $(y(x))^2-ax\ne0$，则
  $$\frac{dy}{dx}=\frac{ay(x)-x^2}{(y(x))^2-ax}.$$
  对 `rel` 关于 $t$ 求导得
  $3x^2+3y^2y'-3a(y+xy')=0$，即得上述公式。
- 3-2：`f` 定义在 `defs.lean` 中；命题为对一切 $x\in\mathbb{R}$，
  `HasDerivAt f (log(1+(x+1)^2) - log(1+x^2)) x`，即
  $f'(x)=\ln(1+(x+1)^2)-\ln(1+x^2)$。
-/

/-- 3-1：隐函数 $x^3+y^3-3axy=0$ 求导；关系仅需在 $x$ 的邻域内成立。 -/
abbrev p3_1_stmt : Prop :=
  ∀ (a : ℝ) (y : ℝ → ℝ) (x dy : ℝ), 0 < a →
    (∀ᶠ t in 𝓝 x, rel a t (y t)) → HasDerivAt y dy x →
    (y x) ^ 2 - a * x ≠ 0 →
    dy = (a * y x - x ^ 2) / ((y x) ^ 2 - a * x)

/-- 3-2：变限积分函数 $f(x)=\int_x^{x+1}\ln(1+t^2)\,dt$ 的导数。 -/
abbrev p3_2_stmt : Prop :=
  ∀ x : ℝ, HasDerivAt f
    (Real.log (1 + (x + 1) ^ 2) - Real.log (1 + x ^ 2)) x

/-- 第 3 题：两个小题的结论同时成立。 -/
abbrev p3_stmt : Prop :=
  p3_1_stmt ∧ p3_2_stmt

end

end awesome_exams.ma101a.final.y2023_fall.p3
