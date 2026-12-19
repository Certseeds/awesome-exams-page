module

public import awesome_exams.ma102a.final.y2022_spring.p5.defs
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p5

open MeasureTheory

@[expose] public section

/-!
# MA102a 2022 春 期末 第 5 题（本题满分 10 分）

原题面：设 $f(x,y)$ 是 $D=\{(x,y):x^2+y^2\le r^2\}$ 上的非负连续函数。
证明：若 $A=\sqrt{a^2+b^2}>r$，则有
$$\frac{m}{A+r}\pi r^2
 \le\iint_D\frac{f(x,y)}{\sqrt{(x-a)^2+(y-b)^2}}\,dx\,dy
 \le\frac{M}{A-r}\pi r^2,$$
其中 $M=\max\{f(x,y):(x,y)\in D\}$，
$m=\min\{f(x,y):(x,y)\in D\}$。

形式化约定：

- 以复平面表示 $\mathbb R^2$（见 `defs.lean`）；`disk5 r` 为闭圆盘
  $\{|z|^2\le r^2\}$，命题中显式假设 $0<r$（保证圆盘非空）。
- $A$ 记为 `A5 a b`，最大值、最小值分别用 `sSup`、`sInf` 记为 `max5 f r`、
  `min5 f r`；题设的紧性与连续性保证它们分别是 $f$ 在 $D$ 上的最大值与最小值。
- 积分是闭圆盘上关于二维 Lebesgue 测度的集合积分；被积函数为
  `integrand5 f a b z` $=f(z)/\|z-(a+bi)\|$。
- `p5_stmt` 同时断言上下界不等式。
-/

/-- 第 5 题命题：闭圆盘上积分满足给定上下界。 -/
abbrev p5_stmt : Prop :=
  ∀ (r : ℝ) (f : ℂ → ℝ) (a b : ℝ),
    0 < r →
    r < A5 a b →
    ContinuousOn f (disk5 r) →
    (∀ z ∈ disk5 r, 0 ≤ f z) →
    min5 f r / (A5 a b + r) * Real.pi * r ^ 2 ≤
        ∫ z in disk5 r, integrand5 f a b z ∧
      (∫ z in disk5 r, integrand5 f a b z) ≤
        max5 f r / (A5 a b - r) * Real.pi * r ^ 2

end

end awesome_exams.ma102a.final.y2022_spring.p5
