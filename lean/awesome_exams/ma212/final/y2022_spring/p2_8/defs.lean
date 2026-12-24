module

public import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_8

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-8 的给定对象

题面：设 $X_1,X_2,X_3,X_4$ 为来自总体 $X\sim N(1,\sigma^2)$ 的样本，
则统计量
$$T=\frac{X_1-X_2}{|X_3+X_4-2|}$$
的分布为 $\underline{\quad\quad\quad}$（请写出分布类型及其参数）。

这里把四个样本写为 `X : Fin 4 → Ω → ℝ`，其中 `X 0, X 1, X 2, X 3`
分别对应 $X_1,X_2,X_3,X_4$。自由度为 $1$ 的 $t$ 分布即标准柯西分布
（位置 $0$、尺度 $1$），Mathlib 中为 `ProbabilityTheory.cauchyMeasure 0 1`。
-/

/-- 第 2-8 题的统计量
$T=\dfrac{X_1-X_2}{|X_3+X_4-2|}$。 -/
noncomputable def stat8 {Ω : Type*} (X : Fin 4 → Ω → ℝ) : Ω → ℝ :=
  fun ω => (X 0 ω - X 1 ω) / |X 2 ω + X 3 ω - 2|

end

end awesome_exams.ma212.final.y2022_spring.p2_8
