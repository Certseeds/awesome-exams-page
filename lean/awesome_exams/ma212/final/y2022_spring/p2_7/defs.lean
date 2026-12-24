module

public import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_7

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-7 的给定对象

题面：设随机变量 $X_1,X_2,X_3$ 相互独立，且都服从参数为 $\lambda$ 的
泊松分布，令 $Y=\frac13(X_1+X_2+X_3)$，则 $Y^2$ 的数学期望等于
$\underline{\quad\quad\quad}$。

这里用 Mathlib 的泊松测度 `Po(ℝ, r)`（把 `poissonMeasure r` 通过自然数
嵌入到 $\mathbb R$）表示参数为 $r=\lambda\in\mathbb R_{\ge0}$ 的泊松分布。
-/

/-- $Y=\dfrac{X_1+X_2+X_3}{3}$。 -/
noncomputable def avg3 {Ω : Type*} (X : Fin 3 → Ω → ℝ) : Ω → ℝ :=
  fun ω => (X 0 ω + X 1 ω + X 2 ω) / 3

end

end awesome_exams.ma212.final.y2022_spring.p2_7
