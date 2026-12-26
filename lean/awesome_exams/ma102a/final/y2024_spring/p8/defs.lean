module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p8

@[expose] public section

/-!
# MA102a 2024 春 期末 第 8 题的给定对象

闭区域为 $D=\{(x,y):x^2+y^2\le 1\}$，内部为开圆盘
$\operatorname{int}D=\{(x,y):x^2+y^2<1\}$，边界为圆周
$\partial D=\{(x,y):x^2+y^2=1\}$，环形域为
$D_\varepsilon=\{(x,y):\varepsilon^2\le x^2+y^2\le 1\}$。
偏导数用 `fderiv` 作用在坐标方向向量上表示。
-/

/-- 题设的闭单位圆盘 $D=\{(x,y):x^2+y^2\le 1\}$。 -/
def D : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- 闭单位圆盘的内部 $\operatorname{int} D=\{(x,y):x^2+y^2<1\}$。 -/
def openDisk : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 < 1}

/-- 圆盘 $D$ 的边界圆周 $\partial D=\{(x,y):x^2+y^2=1\}$。 -/
def boundary : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 = 1}

/-- 环形区域 $D_\varepsilon=\{(x,y):\varepsilon^2\le x^2+y^2\le 1\}$。 -/
def annulus (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | ε ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- $f$ 关于 $x$ 的偏导数。 -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (1, 0)

/-- $f$ 关于 $y$ 的偏导数。 -/
noncomputable def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (0, 1)

/-- 被积函数 $\dfrac{1}{x^2+y^2}\left(x\dfrac{\partial f}{\partial x}
+y\dfrac{\partial f}{\partial y}\right)$。 -/
noncomputable def integrand (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 * partialX f p + p.2 * partialY f p) / (p.1 ^ 2 + p.2 ^ 2)

end

end awesome_exams.ma102a.final.y2024_spring.p8
