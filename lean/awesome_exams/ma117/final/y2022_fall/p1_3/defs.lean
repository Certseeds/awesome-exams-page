module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p1_3

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2022 秋 期末 第 1-3 题（选择题）的给定对象

原题面：曲线 $y=e^{\frac1x}\arctan\dfrac{x^2+x+1}{(x-1)(x+2)}$ 的渐近线条数为
(A) 1，(B) 2，(C) 3，(D) 4。

渐近线分析：
- 定义域为 $x\ne0,1,-2$。
- $x\to0^+$：$\frac1x\to+\infty$，$e^{1/x}\to+\infty$，而
  $\arctan\frac{x^2+x+1}{(x-1)(x+2)}\to\arctan(-\frac12)<0$，
  故 $y\to-\infty$；因此 $x=0$ 是铅直渐近线。
  当 $x\to0^-$ 时 $e^{1/x}\to0$，函数趋于 $0$（有限），不影响结论。
- $x\to1^\pm$：$\arctan$ 的辐角分别趋于 $\pm\infty$，故 $\arctan$ 趋于
  $\pm\frac\pi2$，而 $e^{1/x}\to e$，左右极限有限（$\pm e\pi/2$），
  故 $x=1$ 不是铅直渐近线。
- $x\to-2^\pm$：辐角分别趋于 $\mp\infty$，$e^{1/x}\to e^{-1/2}$，
  左右极限有限，故 $x=-2$ 不是铅直渐近线。
- $x\to+\infty$ 与 $x\to-\infty$：$\frac1x\to0$，$e^{1/x}\to1$，
  且 $\frac{x^2+x+1}{(x-1)(x+2)}=\frac{x^2+x+1}{x^2+x-2}\to1$，
  故 $y\to\arctan1=\frac\pi4$。因此 $y=\frac\pi4$ 是水平渐近线。
- 斜渐近线 $y=mx+b$：因 $y\to\frac\pi4$ 有界，$m=\lim y/x=0$，
  只能是上述水平渐近线；不存在 $m\ne0$ 的斜渐近线。

所以渐近线共 $2$ 条：$x=0$ 与 $y=\frac\pi4$，正确选项为 (B)。
-/

/-- 第 1-3 题的函数
$y=e^{1/x}\arctan\dfrac{x^2+x+1}{(x-1)(x+2)}$。 -/
noncomputable def f1_3 (x : ℝ) : ℝ :=
  Real.exp (1 / x) *
    Real.arctan ((x ^ 2 + x + 1) / ((x - 1) * (x + 2)))

/-- 曲线 $g$ 在 $x=c$ 处有铅直渐近线：至少一侧单侧极限为 $+\infty$ 或 $-\infty$。 -/
def IsVerticalAsymptoteAt1_3 (g : ℝ → ℝ) (c : ℝ) : Prop :=
  Tendsto g (𝓝[<] c) atTop ∨ Tendsto g (𝓝[<] c) atBot ∨
    Tendsto g (𝓝[>] c) atTop ∨ Tendsto g (𝓝[>] c) atBot

/-- 直线 $y=mx+b$ 是曲线 $g$ 的（非铅直）渐近线：
$g(x)-(mx+b)\to0$ 当 $x\to+\infty$ 或 $x\to-\infty$（$m=0$ 时为水平渐近线）。 -/
def IsSlantAsymptote1_3 (g : ℝ → ℝ) (m b : ℝ) : Prop :=
  Tendsto (fun x : ℝ => g x - (m * x + b)) atTop (𝓝 0) ∨
    Tendsto (fun x : ℝ => g x - (m * x + b)) atBot (𝓝 0)

end

end awesome_exams.ma117.final.y2022_fall.p1_3
