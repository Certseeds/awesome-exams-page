module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p8

@[expose] public section

/-!
# MA117 2023 秋 期末 第八题 的给定对象

题面：$f$ 在 $\mathbb R$ 上连续，且满足
$$f(x)\left(\int_0^x f(t)\,dt+1\right)=\tan^{-1}x.$$
这里 $\tan^{-1}x$ 表示反正切 $\arctan x$。

令 $F(x)=\int_0^x f(t)\,dt$，则 $F'=f$、$F(0)=0$，方程给出
$(F(x)+1)^2=1+2\int_0^x\arctan t\,dt
=1+2x\arctan x-\ln(1+x^2)$。
右端恒正（其导数 $2\arctan x$，最小值为 $x=0$ 处的 $1$），
且 $F+1$ 恒正，故
$$f(x)=\frac{\arctan x}{\sqrt{1+2x\arctan x-\ln(1+x^2)}}.$$
-/

/-- 第 8 题的解函数
$f(x)=\dfrac{\arctan x}{\sqrt{1+2x\arctan x-\ln(1+x^2)}}$。 -/
noncomputable def f8 (x : ℝ) : ℝ :=
  Real.arctan x /
    Real.sqrt (1 + 2 * x * Real.arctan x - Real.log (1 + x ^ 2))

end

end awesome_exams.ma117.final.y2023_fall.p8
