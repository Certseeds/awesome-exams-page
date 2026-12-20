module

public import awesome_exams.ma117.final.y2018_fall.p14.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p14

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA117 2018 秋 期末 第十四题（积分计算）

原题面：Evaluate the integrals
- (1) $\displaystyle\int\frac{\sqrt{x-2}}{x+1}\,dx$，$x>2$；
- (2) $\displaystyle\int x\tan^2x\,dx$；
- (3) $\displaystyle\int_1^{\sqrt2}\frac{1}{x\sqrt{x^4-1}}\,dx$；
- (4) $\displaystyle\int x\cos^3x\,dx$。

计算与形式化约定：

- 不定积分采用“验证原函数”的方式编码为 `HasDerivAt`（原函数见 `defs.lean`，
  省略任意常数 $C$）。

14(1)：令 $t=\sqrt{x-2}$，$x=t^2+2$，$dx=2t\,dt$，则
$$\int\frac{\sqrt{x-2}}{x+1}\,dx
  =\int\frac{2t^2}{t^2+3}\,dt
  =2t-2\sqrt3\arctan\frac{t}{\sqrt3}+C.$$
即 $F_1'(x)=\dfrac{\sqrt{x-2}}{x+1}$（$x>2$）。

14(2)：利用 $\tan^2x=\sec^2x-1$，
$$\int x\tan^2x\,dx
  =\int x\sec^2x\,dx-\frac{x^2}{2}
  =x\tan x+\ln|\cos x|-\frac{x^2}{2}+C.$$
即 $F_2'(x)=x\tan^2x$（$\cos x\ne0$）。原题面未指定不定积分区间，
分母/三角函数有定义的区域为 $\cos x\ne0$。

14(3)：令 $u=\sqrt{x^4-1}$，则 $2u\,du=4x^3\,dx$，且
$x^4=u^2+1$，故
$$\int_1^{\sqrt2}\frac{dx}{x\sqrt{x^4-1}}
  =\int_1^{\sqrt2}\frac{x^3\,dx}{x^4\sqrt{x^4-1}}
  =\int_0^{\sqrt3}\frac{du}{2(u^2+1)}
  =\frac12\arctan\sqrt3
  =\frac{\pi}{6}.$$
被积函数在 $x=1$ 处有端点奇性但可积；Lean 的全函数除法在 $x=1$ 处取值
$0$（除以 $0$ 约定），不影响区间积分值。

14(4)：利用 $\cos^3x=(1-\sin^2x)\cos x$ 与分部积分，
$$\int x\cos^3x\,dx
  =x\sin x+\frac23\cos x+\frac19\cos^3x
    -\frac13x\sin^3x+C.$$
即 $F_4'(x)=x\cos^3x$（对一切 $x\in\mathbb R$）。
-/

/-- 14(1)：对 $x>2$，$F_1'(x)=\dfrac{\sqrt{x-2}}{x+1}$。 -/
abbrev p14_1_stmt : Prop :=
  ∀ x : ℝ, 2 < x →
    HasDerivAt F1 (Real.sqrt (x - 2) / (x + 1)) x

/-- 14(2)：对 $\cos x\ne0$，$F_2'(x)=x\tan^2x$。 -/
abbrev p14_2_stmt : Prop :=
  ∀ x : ℝ, Real.cos x ≠ 0 →
    HasDerivAt F2 (x * (Real.tan x) ^ 2) x

/-- 14(3)：$\displaystyle\int_1^{\sqrt2}\frac{dx}{x\sqrt{x^4-1}}=\frac{\pi}{6}$。 -/
abbrev p14_3_stmt : Prop :=
  (∫ x in (1 : ℝ)..(Real.sqrt 2),
      1 / (x * Real.sqrt (x ^ 4 - 1))) = Real.pi / 6

/-- 14(4)：对一切 $x\in\mathbb R$，$F_4'(x)=x\cos^3x$。 -/
abbrev p14_4_stmt : Prop :=
  ∀ x : ℝ, HasDerivAt F4 (x * (Real.cos x) ^ 3) x

/-- 第十四题：四个小题的结论同时成立。 -/
abbrev p14_stmt : Prop :=
  p14_1_stmt ∧ p14_2_stmt ∧ p14_3_stmt ∧ p14_4_stmt

end

end awesome_exams.ma117.final.y2018_fall.p14
