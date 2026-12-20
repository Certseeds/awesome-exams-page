module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p1_2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2022 秋 期末 第 1-2 题（选择题）的给定对象

原题面：设 $f(x)=\dfrac{\tan x}{|x|\left(x-\frac{\pi}{2}\right)^4}$。
下列哪个判断一定正确？
(A) $f$ 在 $x=0$ 连续且 $x=\frac\pi2$ 为跳跃间断点；
(B) $x=0$ 为跳跃间断点且 $f$ 在 $x=\frac\pi2$ 连续；
(C) $x=0$ 为无穷间断点且 $x=\frac\pi2$ 为振荡间断点；
(D) $x=0$ 为跳跃间断点且 $x=\frac\pi2$ 为无穷间断点。

单侧极限分析：
- $x\to0^+$ 时，$\tan x\sim x$，$|x|=x$，$(x-\frac\pi2)^4\to(\frac\pi2)^4$，
  故 $f(x)\to\dfrac{1}{(\pi/2)^4}=\dfrac{16}{\pi^4}$；
- $x\to0^-$ 时，$\tan x\sim x$，$|x|=-x$，
  故 $f(x)\to-\dfrac{1}{(\pi/2)^4}=-\dfrac{16}{\pi^4}$。
  左右极限存在、有限且不相等，故 $x=0$ 为跳跃间断点。
- $x\to(\frac\pi2)^+$ 时，令 $u=x-\frac\pi2>0$，则
  $\tan x=-\cot u\sim -1/u$，分母 $\sim\frac\pi2 u^4$，
  故 $f(x)\sim-\frac{2}{\pi u^5}\to-\infty$；
- $x\to(\frac\pi2)^-$ 时 $u<0$，同理 $f(x)\sim-\frac{2}{\pi u^5}\to+\infty$。
  至少一侧（事实上两侧）趋于无穷，且符号分居两侧，故 $x=\frac\pi2$
  为无穷间断点（不是振荡间断点）。

因此正确选项为 (D)。
-/

/-- 第 1-2 题的函数 $f(x)=\dfrac{\tan x}{|x|(x-\pi/2)^4}$。 -/
noncomputable def f1_2 (x : ℝ) : ℝ :=
  Real.tan x / (|x| * (x - Real.pi / 2) ^ 4)

/-- 函数 $g$ 在 $c$ 处有跳跃间断点：左右极限存在有限但不相等。 -/
def IsJumpDiscontinuityAt1_2 (g : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ l r : ℝ, l ≠ r ∧
    Tendsto g (𝓝[<] c) (𝓝 l) ∧ Tendsto g (𝓝[>] c) (𝓝 r)

/-- 函数 $g$ 在 $c$ 处有无穷间断点：至少一侧单侧极限为 $+\infty$ 或 $-\infty$。 -/
def IsInfiniteDiscontinuityAt1_2 (g : ℝ → ℝ) (c : ℝ) : Prop :=
  Tendsto g (𝓝[<] c) atTop ∨ Tendsto g (𝓝[<] c) atBot ∨
    Tendsto g (𝓝[>] c) atTop ∨ Tendsto g (𝓝[>] c) atBot

end

end awesome_exams.ma117.final.y2022_fall.p1_2
