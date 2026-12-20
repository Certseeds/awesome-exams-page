module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p9

open MeasureTheory
open scoped BigOperators

@[expose] public section

/-!
# MA117 2020 秋 期末 第 9 题（计算题）的给定对象

原题面：设
$$f(n)=\sum_{m=1}^{n}\int_0^m
\cos\frac{2\pi n\lfloor x+1\rfloor}{m}\,dx,$$
其中 $\lfloor x+1\rfloor$ 是不超过 $x+1$ 的最大整数。求 $f(2021)$。

答案：$2112$。

推导：对整数 $m\ge1$，$x\in[j-1,j)$（$j=1,\dots,m$）时
$\lfloor x+1\rfloor=j$；单点 $x=m$ 不影响积分。故
$$\int_0^m\cos\frac{2\pi n\lfloor x+1\rfloor}{m}\,dx
=\sum_{j=1}^{m}\cos\frac{2\pi nj}{m}.$$
记 $r=e^{2\pi i n/m}$：
- 若 $m\mid n$，则 $r=1$，每一项 $\cos(2\pi n j/m)=1$，内层和为 $m$；
- 若 $m\nmid n$，则 $r\ne1$ 且 $r^m=1$，
  $$\sum_{j=1}^m r^j=r\frac{r^m-1}{r-1}=0,$$
  取实部得内层余弦和为 $0$。

因此 $f(n)=\sum_{m\mid n}m=\sigma_1(n)$（$n$ 的所有正因数之和）。
$2021=43\cdot47$（$43,47$ 均为素数），故
$$f(2021)=1+43+47+2021=(1+43)(1+47)=44\cdot48=2112.$$
-/

/-- 第 9 题的函数
$f(n)=\sum_{m=1}^{n}\int_0^{m}
\cos\frac{2\pi n\lfloor x+1\rfloor}{m}\,dx$。 -/
noncomputable def f9 (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n,
    ∫ x in (0 : ℝ)..(m : ℝ),
      Real.cos (2 * Real.pi * (n : ℝ) *
        ((Int.floor (x + 1) : ℤ) : ℝ) / (m : ℝ))

end

end awesome_exams.ma117.final.y2020_fall.p9
