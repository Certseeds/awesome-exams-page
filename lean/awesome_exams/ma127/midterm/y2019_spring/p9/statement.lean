module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p9

@[expose] public section

/-!
# MA127 2019 春 期中 第九题（偏微分方程求函数）

原题面：设 $f(u)$ 可导，$z=f(e^x y)$（$y\ne0$），且
$\dfrac{\partial z}{\partial x}+y\dfrac{\partial z}{\partial y}=1$。
若 $f(1)=0$，求 $f(u)$。

推导：令 $u=e^xy\ne0$，则
$\dfrac{\partial z}{\partial x}=f'(u)e^xy=u f'(u)$，
$\dfrac{\partial z}{\partial y}=f'(u)e^x$，故
$$2u f'(u)=1,\qquad f'(u)=\frac{1}{2u}\quad(u\ne0).$$
在 $u>0$ 上 $f(u)=\frac12\ln u+C$，由 $f(1)=0$ 得 $C=0$；
在 $u<0$ 上 $f(u)=\frac12\ln(-u)+D$，常数 $D$ 不能由 $f(1)=0$
确定。参考答案写成 $\frac12\ln|u|$，相当于额外取了 $D=0$，
题设其实不足以确定负半轴常数。

形式化约定：
- 微分条件限制在 $y\ne0$（即 $u\ne0$），因此只假设 $f$ 在
  $\mathbb R\setminus\{0\}$ 上可导（`DifferentiableOn ℝ f {u | u ≠ 0}`），
  避免在 $u=0$ 处与 $f'(u)=1/(2u)$ 矛盾导致前提恒假；
- 结论分别给出正半轴的唯一结果 $f(u)=\frac12\ln u$
  与负半轴含任意常数 $D$ 的一般形式。
-/

/-- 第 9 题：满足条件的 $f$ 在 $u>0$ 上必为 $\frac12\ln u$，
在 $u<0$ 上为 $\frac12\ln(-u)+D$。 -/
abbrev p9_stmt : Prop :=
  ∀ (f : ℝ → ℝ),
    DifferentiableOn ℝ f {u : ℝ | u ≠ 0} →
    (∀ x y : ℝ, y ≠ 0 →
      deriv (fun s : ℝ => f (Real.exp s * y)) x +
        y * deriv (fun t : ℝ => f (Real.exp x * t)) y = 1) →
    f 1 = 0 →
    (∀ u : ℝ, 0 < u → f u = (1 / 2) * Real.log u) ∧
      ∃ D : ℝ, ∀ u : ℝ, u < 0 → f u = (1 / 2) * Real.log (-u) + D

end

end awesome_exams.ma127.midterm.y2019_spring.p9
