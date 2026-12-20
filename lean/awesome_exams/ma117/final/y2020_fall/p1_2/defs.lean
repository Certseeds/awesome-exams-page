module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA117 2020 秋 期末 第 1-2 题（选择题）的给定对象

原题面：若 $f(x)$ 在 $(-\infty,+\infty)$ 上连续，则下列哪个命题是错误的？
(A) $\int_0^1 f(x)\,dx=\int_0^1 f(t)\,dt$
(B) $\int_0^1 f(x)\,dx=\int_0^1 f(\sin x)\,d(\sin x)$
(C) $d\left(\int_0^x f(t)\,dt\right)=f(x)\,dx$
(D) $d\left(\int_0^{x^2} f(t)\,dt\right)=f(x^2)\,d(x^2)$

答案：(B)。

推理：
- (A) 是定积分中哑变量替换，恒成立；
- (B) 右端 $\int_0^1 f(\sin x)\,d(\sin x)
  =\int_0^1 f(\sin x)\cos x\,dx=\int_0^{\sin 1} f(u)\,du$，
  一般不等于 $\int_0^1 f(u)\,du$（例如 $f\equiv1$ 时左端为 $1$，右端为 $\sin 1\ne1$）；
- (C) 由连续函数的变上限积分求导定理，
  $\frac{d}{dx}\int_0^x f(t)\,dt=f(x)$，故微分等式成立；
- (D) 由链式法则，$\frac{d}{dx}\int_0^{x^2}f(t)\,dt
  =f(x^2)\cdot 2x=f(x^2)\frac{d(x^2)}{dx}$，故微分等式成立。
-/

/-- $[0,1]$ 上 $f$ 的定积分 $\int_0^1 f(x)\,dx$。 -/
noncomputable def int01 (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f x

/-- 选项 (B) 的右端，写成通常积分：
$\int_0^1 f(\sin x)\,d(\sin x)=\int_0^1 f(\sin x)\cos x\,dx$。 -/
noncomputable def intSinSub (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f (Real.sin x) * Real.cos x

end

end awesome_exams.ma117.final.y2020_fall.p1_2
