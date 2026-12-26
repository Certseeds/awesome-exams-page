module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p4

@[expose] public section

open MeasureTheory
open scoped Interval

/-!
# MA127 2021 春 期中 第四题（曲线在 $t=0$ 处的导数）的给定对象

题面向量函数
$$\vec r(t)=f(t)\vec i+g(t)\vec j+h(t)\vec k,$$
其中
$$f(t)=\int_0^t\cos(x^2)\,dx,\qquad
  g(t)=-t\cos t,\qquad
  h(t)=\sum_{n=1}^{\infty}\frac{t^n}{n}.$$
这里 $h(t)$ 用 `tsum` 定义；当 $|t|<1$ 时由
`Real.hasSum_pow_div_log_of_abs_lt_one` 有
$h(t)=-\ln(1-t)$，特别地 $h'(0)=1$。
-/

/-- 第 4 题第一分量 $f(t)=\int_0^t\cos(x^2)\,dx$。 -/
noncomputable def f4 (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, Real.cos (x ^ 2)

/-- 第 4 题第二分量 $g(t)=-t\cos t$。 -/
noncomputable def g4 (t : ℝ) : ℝ :=
  -t * Real.cos t

/-- 第 4 题第三分量 $h(t)=\sum_{n=1}^{\infty}t^n/n$。 -/
noncomputable def h4 (t : ℝ) : ℝ :=
  ∑' n : ℕ, t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)

/-- 第 4 题向量函数 $\vec r(t)=(f(t),g(t),h(t))$。 -/
noncomputable def r4 (t : ℝ) : Fin 3 → ℝ :=
  ![f4 t, g4 t, h4 t]

end

end awesome_exams.ma127.midterm.y2021_spring.p4
