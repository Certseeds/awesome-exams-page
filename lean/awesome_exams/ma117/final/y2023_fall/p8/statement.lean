module

public import awesome_exams.ma117.final.y2023_fall.p8.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p8

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA117 2023 秋 期末 第八题（积分方程求函数）

原题面：若函数 $f$ 在 $(-\infty,+\infty)$ 上连续，且满足
$$f(x)\left(\int_0^x f(t)\,dt+1\right)=\tan^{-1}x,$$
求 $f(x)$。

解：
$$f(x)=\frac{\arctan x}
  {\sqrt{1+2x\arctan x-\ln(1+x^2)}}.$$

计算：令 $F(x)=\int_0^x f(t)\,dt$。由 $f$ 连续，$F$ 可导且
$F'(x)=f(x)$，$F(0)=0$。方程改写为
$$F'(x)\bigl(F(x)+1\bigr)=\arctan x,$$
故
$$\frac{d}{dx}\bigl(F(x)+1\bigr)^2
  =2\bigl(F(x)+1\bigr)f(x)=2\arctan x.$$
从 $0$ 到 $x$ 积分，利用
$\int_0^x\arctan t\,dt
=x\arctan x-\dfrac12\ln(1+x^2)$，得
$$\bigl(F(x)+1\bigr)^2
  =1+2x\arctan x-\ln(1+x^2)=:h(x).$$
因为 $h(0)=1$ 且 $h'(x)=2\arctan x$，$h$ 在 $x=0$ 取最小值 $1$，
所以 $h(x)\ge1>0$ 对所有实数 $x$ 成立。

另外 $F(x)+1$ 连续且处处不为 $0$：若某点 $x_0$ 满足 $F(x_0)+1=0$，
则原方程左边为 $0$，从而 $\arctan x_0=0$，即 $x_0=0$，
但 $F(0)+1=1\ne0$，矛盾。又 $F(0)+1=1>0$，故
$F(x)+1=\sqrt{h(x)}>0$ 对所有 $x\in\mathbb R$。求导得
$$f(x)=F'(x)=\frac{h'(x)}{2\sqrt{h(x)}}
  =\frac{\arctan x}{\sqrt{1+2x\arctan x-\ln(1+x^2)}}.$$

形式化约定：
- 解函数定义在 `defs.lean` 的 `f8` 中；
- 方程中的 $\tan^{-1}x$ 按反正切 `Real.arctan x` 解释；
- “$f$ 在 $\mathbb R$ 上连续”写作 `Continuous f`；
- 命题同时断言解的存在性/回代成立与唯一性：`f8` 在 $\mathbb R$ 上连续且
  对一切 $x\in\mathbb R$ 满足原积分方程，并且任意在 $\mathbb R$ 上连续的解 $f$
  均满足 $f(x)=f8(x)$（分母中的根号内表达式 $1+2x\arctan x-\ln(1+x^2)$
  在 $\mathbb R$ 上恒大于等于 $1$，故公式对所有实数有定义且无奇点）。
-/

/-- 第 8 题：函数
$f_8(x)=\dfrac{\arctan x}{\sqrt{1+2x\arctan x-\ln(1+x^2)}}$ 在 $\mathbb R$ 上连续
且满足 $f_8(x)\left(\int_0^x f_8(t)\,dt+1\right)=\arctan x$，并且它是该积分方程的
唯一连续解。 -/
abbrev p8_stmt : Prop :=
  Continuous f8 ∧
    (∀ x : ℝ,
      f8 x * ((∫ t in (0 : ℝ)..x, f8 t) + 1) = Real.arctan x) ∧
    (∀ f : ℝ → ℝ,
      Continuous f →
      (∀ x : ℝ,
        f x * ((∫ t in (0 : ℝ)..x, f t) + 1) = Real.arctan x) →
      ∀ x : ℝ, f x = f8 x)

end

end awesome_exams.ma117.final.y2023_fall.p8
