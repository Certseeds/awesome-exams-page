module

public import awesome_exams.ma117.final.y2022_fall.p5.defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p5

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2022 秋 期末 第 5 题（计算题）

原题面：设 $f$ 在 $x=1$ 处可导，且 $f(1)=1,\ f'(1)=2$，求
$$\lim_{n\to\infty}\left(f\left(1+\frac1n\right)\right)^n$$

答案：$e^2$。

命题 `p5_stmt` 断言：对任意在 $1$ 处可导的函数 $f:\mathbb R\to\mathbb R$，
若 $f(1)=1$、$f'(1)=2$，则数列极限
$\lim_{n\to\infty}\bigl(f(1+1/n)\bigr)^n=e^2$。

说明：$n=0$ 处的取值不影响 `atTop` 极限；由 $f(1)>0$ 与连续性，
$n$ 充分大时 $f(1+1/n)>0$，取对数合法。
-/

/-- 第 5 题：若 $f$ 在 $1$ 处可导、$f(1)=1$、$f'(1)=2$，则
$\lim_{n\to\infty}(f(1+1/n))^n=e^2$。 -/
abbrev p5_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    DifferentiableAt ℝ f 1 →
    f 1 = 1 →
    deriv f 1 = 2 →
    Tendsto (seq5 f) atTop (𝓝 (Real.exp 2))

end

end awesome_exams.ma117.final.y2022_fall.p5
