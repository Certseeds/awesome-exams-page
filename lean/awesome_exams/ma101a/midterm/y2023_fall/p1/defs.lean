module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2023_fall.p1

@[expose] public section

/-!
# MA101a 2023 秋 期中 第 1 题（计算题 1-1~1-7）的给定对象

- 1-5 的函数：题面定义
  $f(x)=\lim_{n\to\infty}(1+\frac{|x|}{n})^{n/x}$。
  对 $x\ne 0$，由标准极限 $\lim_{n\to\infty}(1+\frac{|x|}{n})^n=e^{|x|}$
  可得 $f(x)=e^{|x|/x}$。题面所求为 $x\to0^+$ 与 $x\to0^-$ 的单侧极限，
  只依赖 $f$ 在 $0$ 的去心邻域上的取值；故这里直接以闭式 `Real.exp (|x| / x)`
  作为 `f` 的定义（$x=0$ 处 Lean 中 `0/0=0`，从而 $f(0)=1$，不影响去心极限）。
-/

/-- 1-5 中的函数：对 $x\ne0$，$f(x)=e^{|x|/x}$（即题面 $n\to\infty$ 极限
$\lim_{n\to\infty}(1+|x|/n)^{n/x}$ 的闭式）；$x=0$ 处取 $e^{0/0}=1$。 -/
noncomputable abbrev f (x : ℝ) : ℝ := Real.exp (|x| / x)

end

end awesome_exams.ma101a.midterm.y2023_fall.p1
