module

public import awesome_exams.ma101a.final.y2021_fall.p1.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2021_fall.p1

@[expose] public section

/-!
# MA101a 2021 秋 期末 第 1 题（计算下列不定积分）

原题面（一、计算下列不定积分）：

- 1-a：$\int x \ln(1+x^2)\,dx$；
- 1-b：$\int \tan^3 x\,dx$；
- 1-c：$\int \frac{3x^2+6x+11}{(x+1)(x^2+2x+5)}\,dx$；
- 1-d：$\int \sqrt{x^2+1}\,dx$。

形式化约定：用 `HasDerivAt` 表达“给出的原函数在指定定义域上可导且导数为被积函数”。

- `p1_a_stmt`：对一切 $x\in\mathbb R$，`Fa` 在 $x$ 处可导且导数为 $x\ln(1+x^2)$。
- `p1_b_stmt`：对一切满足 $\cos x\ne0$ 的实数 $x$，`Fb` 在 $x$ 处可导且导数为
  $\tan^3 x$。限定 $\cos x\ne0$ 是因为原题中 $\tan x$ 及 $\ln|\cos x|$ 要求
  $\cos x\ne0$（等价于 $x$ 不在 $\frac{\pi}{2}+\pi\mathbb Z$ 上）。
- `p1_c_stmt`：对一切 $x\ne-1$，`Fc` 在 $x$ 处可导且导数为
  $\frac{3x^2+6x+11}{(x+1)(x^2+2x+5)}$。$x\ne-1$ 保证第一项对数真数非零，
  且分母 $(x+1)(x^2+2x+5)$ 不为零（$x^2+2x+5=(x+1)^2+4>0$）。
- `p1_d_stmt`：对一切 $x\in\mathbb R$，`Fd` 在 $x$ 处可导且导数为 $\sqrt{x^2+1}$。
- `p1_stmt` 为四个小题结论的合取。
-/

/-- 1-a：对一切实数 $x$，$F_a'(x)=x\ln(1+x^2)$。 -/
abbrev p1_a_stmt : Prop :=
  ∀ x : ℝ, HasDerivAt Fa (x * Real.log (1 + x ^ 2)) x

/-- 1-b：对一切满足 $\cos x\ne0$ 的 $x$，$F_b'(x)=\tan^3 x$。 -/
abbrev p1_b_stmt : Prop :=
  ∀ x : ℝ, Real.cos x ≠ 0 → HasDerivAt Fb (Real.tan x ^ 3) x

/-- 1-c：对一切 $x\ne-1$，$F_c'(x)=\frac{3x^2+6x+11}{(x+1)(x^2+2x+5)}$。 -/
abbrev p1_c_stmt : Prop :=
  ∀ x : ℝ, x ≠ -1 →
    HasDerivAt Fc ((3 * x ^ 2 + 6 * x + 11) / ((x + 1) * (x ^ 2 + 2 * x + 5))) x

/-- 1-d：对一切实数 $x$，$F_d'(x)=\sqrt{x^2+1}$。 -/
abbrev p1_d_stmt : Prop :=
  ∀ x : ℝ, HasDerivAt Fd (Real.sqrt (x ^ 2 + 1)) x

/-- 第 1 题：四个不定积分结论同时成立。 -/
abbrev p1_stmt : Prop :=
  p1_a_stmt ∧ p1_b_stmt ∧ p1_c_stmt ∧ p1_d_stmt

end

end awesome_exams.ma101a.final.y2021_fall.p1
