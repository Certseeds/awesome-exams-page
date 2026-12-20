module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p1_5

@[expose] public section

/-!
# MA117 2021 秋 期末 第 1-5 题（选择题）的给定对象

原题面：方程
$$5x-2-\int_0^x\frac{dt}{1+t^8}=0$$
在 $(0,1)$ 内的实根个数是
(A) $0$；(B) $1$；(C) $2$；(D) 大于 $2$。

答案：(B) $1$。

推理：令
$$f(x)=5x-2-\int_0^x\frac{dt}{1+t^8}.$$
则 $f(0)=-2<0$；$f(1)=3-\int_0^1\frac{dt}{1+t^8}>3-1=2>0$
（也可由 $\frac12\le\frac1{1+t^8}\le1$ 得 $\frac12\le\int_0^1\le1$，
从而 $f(1)\ge2$）。又当 $x\in(0,1)$ 时 $0<\frac1{1+x^8}<1$，故
$$f'(x)=5-\frac1{1+x^8}>4>0,$$
$f$ 在 $[0,1]$ 上严格递增。由介值定理与单调性，$f$ 在 $(0,1)$ 内恰有一个零点。
-/

/-- 第 1-5 题的被积函数 $\dfrac1{1+t^8}$。 -/
noncomputable def integrand1_5 (t : ℝ) : ℝ := 1 / (1 + t ^ 8)

/-- 第 1-5 题的函数 $f(x)=5x-2-\int_0^x\frac{dt}{1+t^8}$。 -/
noncomputable def f1_5 (x : ℝ) : ℝ :=
  5 * x - 2 - ∫ t in (0 : ℝ)..x, integrand1_5 t

end

end awesome_exams.ma117.final.y2021_fall.p1_5
