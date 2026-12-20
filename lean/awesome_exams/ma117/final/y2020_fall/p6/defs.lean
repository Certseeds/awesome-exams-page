module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p6

@[expose] public section

/-!
# MA117 2020 秋 期末 第 6 题（计算/作图题）的给定对象

原题面：
- 6-1：对 $y=\frac{x^2+1}{x+1}$，找出所有可能存在的局部极值点与绝对极值点的坐标，
  以及拐点；
- 6-2：画出上述函数的图形（标出所有渐近线与一些特殊点，如局部极大、极小点，
  拐点，截距）。

函数分析（定义域 $x\ne-1$）：$y=x-1+\frac2{x+1}$，
$$y'=1-\frac2{(x+1)^2}=\frac{(x+1)^2-2}{(x+1)^2},\qquad
y''=\frac4{(x+1)^3}.$$
- $y'=0\iff x=-1\pm\sqrt2$；
  - $x=-1-\sqrt2$（$x+1=-\sqrt2<0$）处 $y''<0$，局部极大值
    $y=-2-2\sqrt2$；
  - $x=-1+\sqrt2$（$x+1=\sqrt2>0$）处 $y''>0$，局部极小值
    $y=-2+2\sqrt2$；
  - 无其他驻点，故它们是全部局部极值点。
- 在定义域 $\mathbb{R}\setminus\{-1\}$ 上：$x\to-\infty$ 与 $x\to-1^-$ 时
  $y\to-\infty$，故无绝对最小值；$x\to+\infty$ 与 $x\to-1^+$ 时
  $y\to+\infty$，故无绝对最大值。
- $y''=\frac4{(x+1)^3}$ 在定义域上恒不为 $0$，且在 $(-\infty,-1)$ 上恒负、
  在 $(-1,+\infty)$ 上恒正，故无拐点。
- 渐近线：竖直渐近线 $x=-1$，斜渐近线 $y=x-1$；截距：$y$ 轴截距 $(0,1)$，
  无 $x$ 轴截距。
-/

/-- 第 6 题给定函数 $y=\dfrac{x^2+1}{x+1}$（自然定义域 $x\ne-1$）。 -/
noncomputable def f6 (x : ℝ) : ℝ := (x ^ 2 + 1) / (x + 1)

/-- 曲线 $y=f(x)$ 在 $x$ 处有拐点：$f''(x)$ 存在，且存在 $\delta>0$ 使
$f''$ 在 $(x-\delta,x)$ 与 $(x,x+\delta)$ 上异号（左负右正或左正右负）。 -/
def IsInflectionPoint (f : ℝ → ℝ) (x : ℝ) : Prop :=
  DifferentiableAt ℝ (deriv f) x ∧
    ∃ δ : ℝ, 0 < δ ∧
      (((∀ y ∈ Set.Ioo (x - δ) x, deriv (deriv f) y < 0) ∧
          ∀ y ∈ Set.Ioo x (x + δ), 0 < deriv (deriv f) y) ∨
        ((∀ y ∈ Set.Ioo (x - δ) x, 0 < deriv (deriv f) y) ∧
          ∀ y ∈ Set.Ioo x (x + δ), deriv (deriv f) y < 0))

end

end awesome_exams.ma117.final.y2020_fall.p6
