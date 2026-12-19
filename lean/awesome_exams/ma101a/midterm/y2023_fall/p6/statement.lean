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

题面：当 $|x|\ge1$ 时 $f(x)=0$；当 $|x|<1$ 时
$f(x)=e^{-\frac{1}{1-x^2}}\sin\frac{1}{1-x^2}$。证明：$f(x)$ 在 $(-\infty,+\infty)$ 上一致连续。
-/

/-- 第 6 题：$f$ 在 $\mathbb R$ 上一致连续。 -/
abbrev p6_stmt : Prop :=
  UniformContinuousOn f Set.univ

end

end awesome_exams.ma101a.midterm.y2023_fall.p6
