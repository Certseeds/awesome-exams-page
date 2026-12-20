module

public import awesome_exams.ma117.final.y2023_fall.p1_3.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p1_3

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2023 秋 期末 选择题 1-3

原题面：曲线 $e^{x-y}+x(x+2y)=x+\sin x+1$ 在点 $(0,0)$ 处的切线方程是
(A) $x+y=0$；(B) $x-y=0$；(C) $x+2y=0$；(D) $x-2y=0$。

正确选项为 **(A)**。

计算：点 $(0,0)$ 满足曲线方程（两边均为 $1$）。设 $y=y(x)$ 为曲线在原点
附近的隐函数分支，$y(0)=0$。两边对 $x$ 求导：
$$e^{x-y}(1-y')
  +(x+2y)+x(1+2y')
  =1+\cos x.$$
代入 $x=0,y=0$ 得
$$1\cdot(1-y')+0+0=1+1=2,$$
故 $y'(0)=-1$。因此切线过原点且斜率为 $-1$，方程为
$y=-x$，即 $x+y=0$。

形式化约定：
- 曲线方程定义在 `defs.lean` 的 `rel1_3` 中；
- 命题同时断言存在性与斜率唯一性：
  1. 存在原点附近的隐函数分支 $y:\mathbb R\to\mathbb R$，满足 $y(0)=0$、
     在 $0$ 的某邻域内有 `rel1_3 x (y x)`，且 `HasDerivAt y (-1) 0`；
  2. 对任意满足上述条件且 `HasDerivAt y dy 0` 的分支，必有 `dy = -1`
     （对应切线 $x+y=0$）。
-/

/-- 第 1-3 题（正确选项 A）：方程 $e^{x-y}+x(x+2y)=x+\sin x+1$ 在原点附近存在
满足 $y(0)=0$ 且 $y'(0)=-1$ 的局部隐函数分支，且任意此类可导分支均满足
$y'(0)=-1$（故切线为 $x+y=0$）。 -/
abbrev p1_3_stmt : Prop :=
  (∃ y : ℝ → ℝ,
    y 0 = 0 ∧
    (∀ᶠ x in 𝓝 (0 : ℝ), rel1_3 x (y x)) ∧
    HasDerivAt y (-1) 0) ∧
  (∀ (y : ℝ → ℝ) (dy : ℝ),
    y 0 = 0 →
    (∀ᶠ x in 𝓝 (0 : ℝ), rel1_3 x (y x)) →
    HasDerivAt y dy 0 →
    dy = -1)

end

end awesome_exams.ma117.final.y2023_fall.p1_3
