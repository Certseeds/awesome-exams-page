module

public import awesome_exams.ma117.final.y2015_fall.p4.defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p4

@[expose] public section

/-!
# MA117 2015 秋 期末 第 4 题

原题面：
$$f(x)=
\begin{cases}
\dfrac{\sin ax}{\sqrt{1-\cos x}}, & x<0,\\
b, & x=0,\\
\dfrac1x\bigl[\ln x-\ln(x^2+x)\bigr], & x>0,
\end{cases}$$
问 $a,b$ 取何值时，$f(x)$ 在 $(-\pi,\pi)$ 内连续。

笔误说明：题面分段函数第一行分母原写作 `\sqrt{1-\cos x,}`（右括号内侧带逗号），
按笔误处理，形式化中采用 $\sqrt{1-\cos x}$。

计算：
- $x\to0^-$ 时，$\sqrt{1-\cos x}=\sqrt{2}\left|\sin\dfrac x2\right|
  \sim-\dfrac{x}{\sqrt2}$（因 $x<0$），
  $\sin(ax)\sim ax$，故
  $$\lim_{x\to0^-}f(x)=\frac{ax}{-x/\sqrt2}=-a\sqrt2;$$
- $x\to0^+$ 时，$\ln x-\ln(x^2+x)=-\ln(1+x)$，故
  $$\lim_{x\to0^+}f(x)=\lim_{x\to0^+}-\frac{\ln(1+x)}{x}=-1;$$
- 在 $(-\pi,0)\cup(0,\pi)$ 内，两个分段表达式均由连续函数复合与商构成，
  分母非零，故自动连续；只需在 $x=0$ 处连续，即
  $$-a\sqrt2=-1=b,$$
  解得 $a=\dfrac1{\sqrt2}$、$b=-1$。反过来此时两单侧极限均等于 $b$，故连续。

形式化约定：
- 分段函数定义在 `defs.lean` 的 `f4 (a b)`，其中 $x>0$ 分支按题面写作
  `(1 / x) * (Real.log x - Real.log (x ^ 2 + x))`；
- “在 $(-\pi,\pi)$ 内连续”写成 `ContinuousOn (f4 a b) (Set.Ioo (-Real.pi) Real.pi)`；
- 命题直接断言连续性的充要条件为 `a = 1 / Real.sqrt 2 ∧ b = -1`。
-/

/-- 第 4 题：分段函数 `f4 a b` 在 $(-\pi,\pi)$ 内连续，当且仅当
$a=1/\sqrt2$ 且 $b=-1$。 -/
abbrev p4_stmt : Prop :=
  ∀ a b : ℝ,
    ContinuousOn (f4 a b) (Set.Ioo (-Real.pi) Real.pi) ↔
      a = 1 / Real.sqrt 2 ∧ b = -1

end

end awesome_exams.ma117.final.y2015_fall.p4
