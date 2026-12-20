module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p17

@[expose] public section

/-!
# MA117 2018 秋 期末 第十七题（伯努利微分方程）的给定对象

题面方程
$$x^2y'+2xy=y^3\quad\Longleftrightarrow\quad y'=\frac{y^3-2xy}{x^2}.$$
这里定义右端 `rhs x y`、任意不含 $0$ 区间 $I\subseteq\mathbb R$ 上的方程解谓词
`SolvesODE I y`、通解族 `fam C x` 以及“根号内表达式在 $I$ 上恒正”谓词
`PositiveRadicand I C`。
-/

/-- 第 17 题方程解出 $y'$ 后的右端 $\dfrac{y^3-2xy}{x^2}$。 -/
noncomputable def rhs (x y : ℝ) : ℝ :=
  (y ^ 3 - 2 * x * y) / x ^ 2

/-- 函数 $y:\mathbb R\to\mathbb R$ 在集合 $I\subseteq\mathbb R$ 上满足方程
$x^2y'+2xy=y^3$（化为 $y'=\mathrm{rhs}(x,y)$）。 -/
def SolvesODE (I : Set ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, HasDerivAt y (rhs x (y x)) x

/-- 方程的非零通解分支（正号）：
$y_C(x)=\dfrac{1}{\sqrt{\dfrac{2}{5x}+Cx^4}}$。 -/
noncomputable def fam (C x : ℝ) : ℝ :=
  1 / Real.sqrt (2 / (5 * x) + C * x ^ 4)

/-- 根号内表达式在 $I$ 上恒正。 -/
def PositiveRadicand (I : Set ℝ) (C : ℝ) : Prop :=
  ∀ x ∈ I, 0 < 2 / (5 * x) + C * x ^ 4

end

end awesome_exams.ma117.final.y2018_fall.p17
