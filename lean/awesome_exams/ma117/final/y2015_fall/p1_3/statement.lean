module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p1_3

open MeasureTheory

@[expose] public section

/-!
# MA117 2015 秋 期末 选择题 1-3

原题面：设 $f$ 有一阶连续导数，
$$I=\int_0^\pi f(\cos x)\cos x\,dx-\int_0^\pi f'(\cos x)\sin^2 x\,dx,$$
则 (A) $0$；(B) $1$；(C) $\pi$；(D) $\pi/2$。

正确选项为 **(A)** $I=0$。原因：由链式法则，
$$\frac{d}{dx}\bigl[f(\cos x)\sin x\bigr]
  = -f'(\cos x)\sin^2 x+f(\cos x)\cos x,$$
被积函数之差正是 $f(\cos x)\sin x$ 的导数；由微积分基本定理，
$$I=\bigl[f(\cos x)\sin x\bigr]_0^\pi
  = f(-1)\sin\pi-f(1)\sin 0=0.$$

形式化约定：
- “$f$ 有一阶连续导数”编码为 `ContDiff ℝ 1 f`（在 $\mathbb{R}$ 上一阶连续可微）；
- 导数 $f'$ 用 Mathlib 的 `deriv f`；定积分用区间积分 `∫ x in a..b, ...`；
- 命题直接断言 $I=0$，即正确选项 (A)。
-/

/-- 第 1-3 题（正确选项 A）：对任意一阶连续可微函数 $f:\mathbb{R}\to\mathbb{R}$，
$$\int_0^\pi f(\cos x)\cos x\,dx-\int_0^\pi f'(\cos x)\sin^2 x\,dx=0.$$ -/
abbrev p1_3_stmt : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
    (∫ x in (0 : ℝ)..Real.pi, f (Real.cos x) * Real.cos x) -
      (∫ x in (0 : ℝ)..Real.pi, deriv f (Real.cos x) * Real.sin x ^ 2) = 0

end

end awesome_exams.ma117.final.y2015_fall.p1_3
