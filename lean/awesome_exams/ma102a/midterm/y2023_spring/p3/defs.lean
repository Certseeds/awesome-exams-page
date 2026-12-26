module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p3

open MeasureTheory

@[expose] public section

/-- $[a,b]$ 上的 Riemann 可积性编码：在 $[a,b]$ 上 Lebesgue（Bochner）可积
（`IntervalIntegrable f volume a b`）且在闭区间 $[a,b]$ 上有界。
由于古典 Riemann 可积函数必有界，而有界区间上的 Riemann 可积函数必 Lebesgue 可积，
该编码保留了本题 3-1（平方根仍 Riemann 可积）与 3-2（倒数平方根可能因无界而不可 Riemann 积，
尽管其 Lebesgue 反常积分收敛）的精确区分。 -/
def RiemannIntegrableOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  IntervalIntegrable f volume a b ∧ ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M

/-- 3-2 参考答案中的反例函数：在 $[0,1]$ 上 $f(0)=1$、$f(x)=x$（$0<x\le 1$），其余处取 $0$。
该函数在 $[0,1]$ 上处处严格大于 $0$、有界（界为 $1$）且 Riemann 可积，
但 $1/\sqrt{f(x)}$ 在 $0$ 的任意右邻域内无界。 -/
noncomputable def counterexampleFun (x : ℝ) : ℝ :=
  if x = 0 then 1 else if x ∈ Set.Ioc (0 : ℝ) 1 then x else 0

end

end awesome_exams.ma102a.midterm.y2023_spring.p3
