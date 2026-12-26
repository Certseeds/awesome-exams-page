module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_7

open MeasureTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-7 的给定对象

原题面：某考试 60 分及格。设学生 $A$ 的成绩服从正态分布 $N(65,a^2)$，
学生 $B$ 的成绩服从正态分布 $N(60+a,10^2)$。
若 $A$ 及格的概率不低于 $B$ 及格的概率，则 $a$ 的取值范围为
$\underline{\quad\quad\quad}$。

独立核算与答案：设 $a>0$（标准差为正参数）。标准化得
$$P(A\ge60)=\Phi\!\left(\frac{5}{a}\right),\qquad
P(B\ge60)=\Phi\!\left(\frac{a}{10}\right),$$
其中 $\Phi$ 为标准正态分布函数且严格单调递增。故
$$P(A\ge60)\ge P(B\ge60)
\iff \frac5a\ge\frac a{10}
\iff a^2\le50
\iff 0<a\le5\sqrt2.$$

建模说明：`scoreA27 a` 为 $N(65,a^2)$（第二参数 `Real.toNNReal (a^2)`
是方差），`scoreB27 a` 为 $N(60+a,100)$。命题对任意 $a>0$ 断言
$LHS\ge RHS$ 与 $a\le5\sqrt2$ 等价。
-/

/-- 学生 $A$ 的成绩分布 $N(65,a^2)$。 -/
noncomputable def scoreA27 (a : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal 65 (Real.toNNReal (a ^ 2))

/-- 学生 $B$ 的成绩分布 $N(60+a,10^2)$。 -/
noncomputable def scoreB27 (a : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (60 + a) (100 : ℝ≥0)

end

end awesome_exams.ma212.midterm.y2023_fall.p2_7
