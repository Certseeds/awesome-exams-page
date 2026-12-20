module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p8

@[expose] public section

/-!
# MA117 2021 秋 期末 第 8 题（计算题）的给定对象

原题面：计算下列极限：
- 8-1：$\lim\limits_{x\to0}\dfrac{(1+x)^{1/x}-e}{x}$；
- 8-2：$\lim\limits_{x\to0}\dfrac{3\sin x+x^2\cos\frac1x}{(1+\cos x)\ln(1+x)}$。

答案与推导：
- 8-1：答案 $-\dfrac e2$。
  令 $u(x)=\dfrac{\ln(1+x)}{x}=1-\dfrac x2+O(x^2)$，则
  $(1+x)^{1/x}=e^{u(x)}=e\left(1-\dfrac x2+O(x^2)\right)$，
  故 $\dfrac{(1+x)^{1/x}-e}{x}\to-\dfrac e2$。
- 8-2：答案 $\dfrac32$。
  当 $x\to0$ 时 $1+\cos x\to2$，$\ln(1+x)\sim x$，
  $3\sin x\sim3x$，而 $|x^2\cos(1/x)|\le x^2=o(x)$，
  故分子 $\sim3x$、分母 $\sim2x$，比值趋于 $\dfrac32$。
- 两式在 $x=0$ 处分母为零（Lean 中约定 $0/0=0$），极限均用去心邻域滤子
  `𝓝[≠] 0` 表述。
-/

/-- 第 8-1 题的表达式 $\dfrac{(1+x)^{1/x}-e}{x}$。 -/
noncomputable def expr8_1 (x : ℝ) : ℝ :=
  (Real.rpow (1 + x) (1 / x) - Real.exp 1) / x

/-- 第 8-2 题的表达式
$\dfrac{3\sin x+x^2\cos(1/x)}{(1+\cos x)\ln(1+x)}$。 -/
noncomputable def expr8_2 (x : ℝ) : ℝ :=
  (3 * Real.sin x + x ^ 2 * Real.cos (1 / x)) /
    ((1 + Real.cos x) * Real.log (1 + x))

end

end awesome_exams.ma117.final.y2021_fall.p8
