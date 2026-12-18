module

public import awesome_exams.ma101a.midterm.y2023_fall.p6.defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2023_fall.p6

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2023 秋 期中 第 6 题（分段函数的一致连续性）

原题面：当 $|x|\ge1$ 时 $f(x)=0$；当 $|x|<1$ 时
$f(x)=e^{\frac{1}{1-x^2}}\sin\frac{1}{1-x^2}$。证明：$f(x)$ 在 $(-\infty,+\infty)$ 上一致连续。

**按字面该命题为假**：$x\to1^-$ 时 $t=1/(1-x^2)\to+\infty$，$f(x)=e^t\sin t$ 无界
（$t=\pi/2+2\pi k$），故 $f$ 不一致连续（甚至不连续）。`p6_stmt` 因此取原命题的否定：
`¬ UniformContinuousOn f Set.univ`。回忆版可能漏了 $e^{-\frac1{1-x^2}}$ 的负号；
若原意为负指数版本，则 `UniformContinuousOn f Set.univ` 为真，见答案说明。
-/

/-- 第 6 题（按题面字面）：$f$ 在 $\mathbb R$ 上不一致连续。 -/
abbrev p6_stmt : Prop :=
  ¬ UniformContinuousOn f Set.univ

end

end awesome_exams.ma101a.midterm.y2023_fall.p6
