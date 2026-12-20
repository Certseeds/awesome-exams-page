module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p15

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA117 2018 秋 期末 第十五题（积分方程）

原题面：If $f(x)$ is continuous with
$$f(x)=x\sin x+\int_0^{\pi/4}f(2x)\,dx,$$
find the integral $\displaystyle\int_0^{\pi/2}f(x)\,dx$.

计算：方程右端积分是一个与 $x$ 无关的常数
$$C=\int_0^{\pi/4}f(2x)\,dx,$$
故 $f(x)=x\sin x+C$。记
$$I=\int_0^{\pi/2}f(x)\,dx.$$
作换元 $u=2x$ 得
$$C=\int_0^{\pi/4}f(2x)\,dx
  =\frac12\int_0^{\pi/2}f(u)\,du=\frac I2.$$
另一方面
$$I=\int_0^{\pi/2}x\sin x\,dx+\frac{\pi}{2}C
  =1+\frac{\pi}{2}\cdot\frac I2
  =1+\frac{\pi}{4}I,$$
其中 $\int_0^{\pi/2}x\sin x\,dx=[-x\cos x+\sin x]_0^{\pi/2}=1$。
解得
$$I=\frac{1}{1-\frac\pi4}=\frac{4}{4-\pi}.$$

形式化约定：

- 题设中的 $f$ 连续取在 $\mathbb R$ 上：`Continuous f`；
- 积分方程写作对一切 $x\in\mathbb R$，
  `f x = x * Real.sin x + ∫ t in (0 : ℝ)..(Real.pi / 4), f (2 * t)`；
- 结论为 `∫ x in (0 : ℝ)..(Real.pi / 2), f x = 4 / (4 - Real.pi)`；
- 由于常数积分方程确定唯一的 $f$（在上述方程下），命题以“对所有满足题设的
  连续 $f$”的全称形式陈述。
-/

/-- 第 15 题：若 $f$ 连续且
$f(x)=x\sin x+\int_0^{\pi/4}f(2t)\,dt$，则
$\displaystyle\int_0^{\pi/2}f(x)\,dx=\frac{4}{4-\pi}$。 -/
abbrev p15_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    Continuous f →
    (∀ x : ℝ, f x = x * Real.sin x +
      (∫ t in (0 : ℝ)..(Real.pi / 4), f (2 * t))) →
    (∫ x in (0 : ℝ)..(Real.pi / 2), f x) = 4 / (4 - Real.pi)

end

end awesome_exams.ma117.final.y2018_fall.p15
