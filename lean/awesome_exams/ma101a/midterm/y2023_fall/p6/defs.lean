module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2023_fall.p6

@[expose] public section

/-!
# MA101a 2023 秋 期中 第 6 题的给定函数

原题面：当 $|x|\ge1$ 时 $f(x)=0$；当 $|x|<1$ 时
$f(x)=e^{\frac{1}{1-x^2}}\sin\frac{1}{1-x^2}$。

**数学核查（按字面）**：对 $|x|<1$，令 $t=1/(1-x^2)$；当 $x\to1^-$ 时 $t\to+\infty$，
$f(x)=e^t\sin t$ 无界（取 $t=\pi/2+2\pi k$ 时 $f=e^t\to+\infty$）。故按题面字面
$f$ 在 $\mathbb R$ 上**不一致连续**；回忆版很可能把 $e^{-\frac1{1-x^2}}$ 的负号漏掉
（若为负指数则结论为真）。此处按题面字面定义 `f`，`statement` 取一致连续命题的否定。
-/

/-- 分段函数：$|x|<1$ 时 $e^{1/(1-x^2)}\sin(1/(1-x^2))$，否则 $0$。 -/
noncomputable def f (x : ℝ) : ℝ :=
  if |x| < 1 then
    Real.exp (1 / (1 - x ^ 2)) * Real.sin (1 / (1 - x ^ 2))
  else 0

end

end awesome_exams.ma101a.midterm.y2023_fall.p6
