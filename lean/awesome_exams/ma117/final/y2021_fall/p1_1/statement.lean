module

public import awesome_exams.ma117.final.y2021_fall.p1_1.defs -- shake: keep
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p1_1

open MeasureTheory

@[expose] public section

/-!
# MA117 2021 秋 期末 第 1-1 题（选择题）

原题面：设 $f(x)$ 在 $[-a,a]$（$a>0$）上连续，则
$$\int_{-a}^{a} f(x)\,dx=$$
(A) $\int_0^a (f(x)+f(-x))\,dx$；
(B) $\int_0^a (f(x)-f(-x))\,dx$；
(C) $0$；
(D) $2\int_0^a f(x)\,dx$。

正确选项：(A)。

命题 `p1_1_stmt` 直接断言对任意 $a>0$ 与任意在 $[-a,a]$ 上连续的 $f$，
$\int_{-a}^{a}f(x)\,dx=\int_0^a(f(x)+f(-x))\,dx$。
-/

/-- 第 1-1 题：$\int_{-a}^{a}f(x)\,dx=\int_0^a(f(x)+f(-x))\,dx$
（对应选项 (A)）。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (a : ℝ) (f : ℝ → ℝ),
    0 < a → ContinuousOn f (Set.Icc (-a) a) →
      (∫ x in (-a)..a, f x) = ∫ x in (0 : ℝ)..a, (f x + f (-x))

end

end awesome_exams.ma117.final.y2021_fall.p1_1
