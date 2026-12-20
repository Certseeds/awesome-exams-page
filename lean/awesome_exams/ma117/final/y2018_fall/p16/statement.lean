module

public import awesome_exams.ma117.final.y2018_fall.p16.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p16

@[expose] public section

/-!
# MA117 2018 秋 期末 第十六题（一阶线性微分方程）

原题面：Solve the differential equation
$$\frac{dy}{dx}=xy+3x-2y-6.$$

计算：右端可因式分解为
$$\frac{dy}{dx}=(x-2)(y+3),$$
这是可分离变量方程：
$$\frac{dy}{y+3}=(x-2)\,dx
  \implies \ln|y+3|=\frac{(x-2)^2}{2}+\widetilde C,$$
故通解为
$$y=-3+C\,e^{(x-2)^2/2},\qquad C\in\mathbb R.$$
其中 $C=0$ 对应常值解 $y\equiv-3$。验证：对
$y_C(x)=-3+C e^{(x-2)^2/2}$，
$$y_C'(x)=C(x-2)e^{(x-2)^2/2}=(x-2)(y_C+3).$$

形式化约定：

- 方程右端定义在 `defs.lean` 的 `rhs` 中；
- 在实数域 $\mathbb R$ 上求解，题面没有给出初值条件，故求通解；
- 命题用双向等价刻画通解：对任意 $y:\mathbb R\to\mathbb R$，
  `(∀ x, HasDerivAt y (rhs x (y x)) x) ↔ ∃ C : ℝ, ∀ x, y x = -3 + C * Real.exp ((x - 2)^2 / 2)`；
- 正向（任意可微解必具此形式）由考察
  $\bigl(y(x)+3\bigr)e^{-(x-2)^2/2}$ 的导数为 $0$ 得常值完成；
  反向直接求导验证。
-/

/-- 第 16 题：微分方程 $\dfrac{dy}{dx}=xy+3x-2y-6$ 在 $\mathbb R$ 上的
通解为 $y=-3+C e^{(x-2)^2/2}$（$C\in\mathbb R$ 为任意常数）。 -/
abbrev p16_stmt : Prop :=
  ∀ y : ℝ → ℝ,
    (∀ x : ℝ, HasDerivAt y (rhs x (y x)) x) ↔
      ∃ C : ℝ, ∀ x : ℝ, y x = -3 + C * Real.exp ((x - 2) ^ 2 / 2)

end

end awesome_exams.ma117.final.y2018_fall.p16
