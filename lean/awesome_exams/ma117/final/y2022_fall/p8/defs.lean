module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p8

@[expose] public section

/-!
# MA117 2022 秋 期末 第 8 题（证明题）的给定对象

原题面：设 $f(x)$ 在 $[0,1]$ 上连续、在 $(0,1)$ 内可导，且
$f(0)=f(1)=0$，$f(\frac12)=1$。证明：
- 8-1：存在 $c\in(\frac12,1)$，使得 $f(c)=c$；
- 8-2：对任意实数 $k$，存在 $\xi\in(0,c)$，使得
  $f'(\xi)-k|f(\xi)-\xi|=1$。

证明思路：
- 8-1：令 $g(x)=f(x)-x$。则 $g$ 在 $[0,1]$ 连续，
  $g(\frac12)=1-\frac12=\frac12>0$，$g(1)=0-1=-1<0$；
  由介值定理存在 $c\in(\frac12,1)$ 使 $g(c)=0$，即 $f(c)=c$。
- 8-2：对任意满足 $f(c)=c$ 的 $c\in(\frac12,1)$（包括 8-1 得到的 $c$）都成立。
  仍令 $g(x)=f(x)-x$，则 $g(0)=g(c)=0$ 且
  $g(\frac12)=\frac12>0$。取 $g>0$ 在 $(0,c)$ 中连通分支
  $(\alpha,\beta)$，使 $\frac12\in(\alpha,\beta)$；则
  $g(\alpha)=g(\beta)=0$（端点可在 $0$ 或 $c$），且 $g>0$ 于 $(\alpha,\beta)$。
  对任意 $k\in\mathbb R$，令 $H(x)=g(x)e^{-kx}$。$H$ 在 $[\alpha,\beta]$
  连续、在 $(\alpha,\beta)$ 可导，两端为 $0$ 而在 $\frac12$ 处 $>0$，
  故在某个内点 $\xi\in(\alpha,\beta)\subset(0,c)$ 取得正的最大值，从而
  $H'(\xi)=0$，即 $g'(\xi)=k g(\xi)=k|g(\xi)|$。由于 $\xi\in(0,1)$ 且
  $f$ 在 $(0,1)$ 可导，$f'(\xi)=g'(\xi)+1$，于是
  $f'(\xi)-k|f(\xi)-\xi|=1$。

形式化约定：`Preconditions8 f` 编码 $f$ 在 $[0,1]$ 连续、在 $(0,1)$ 可导、
$f(0)=f(1)=0$、$f(1/2)=1$。
-/

/-- 第 8 题的函数 $f$ 满足的题设条件：
$[0,1]$ 连续、$(0,1)$ 可导、$f(0)=f(1)=0$、$f(1/2)=1$。 -/
def Preconditions8 (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc (0 : ℝ) 1) ∧
    DifferentiableOn ℝ f (Set.Ioo (0 : ℝ) 1) ∧
    f 0 = 0 ∧ f 1 = 0 ∧ f (1 / 2) = 1

/-- 8-1 中的点 $c$：$\frac12<c<1$ 且 $f(c)=c$。 -/
def IsC8 (f : ℝ → ℝ) (c : ℝ) : Prop :=
  1 / 2 < c ∧ c < 1 ∧ f c = c

end

end awesome_exams.ma117.final.y2022_fall.p8
