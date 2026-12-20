module

public import awesome_exams.ma117.final.y2023_fall.p2_4.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p2_4

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA117 2023 秋 期末 填空题 2-4

原题面：
$$\int_0^a x^2\sqrt{a^2-x^2}\,dx=\underline{\quad\quad\quad}.$$

答案：$\dfrac{\pi a^4}{16}$（按通常参数约定 $a>0$）。

计算：令 $x=a\sin\theta$（$\theta:0\to\pi/2$），则
$dx=a\cos\theta\,d\theta$，$\sqrt{a^2-x^2}=a\cos\theta$，故
$$\int_0^a x^2\sqrt{a^2-x^2}\,dx
  =\int_0^{\pi/2}a^4\sin^2\theta\cos^2\theta\,d\theta
  =a^4\int_0^{\pi/2}\frac14\sin^2(2\theta)\,d\theta
  =\frac{a^4}{8}\cdot\frac\pi2
  =\frac{\pi a^4}{16}.$$

形式化约定：
- 被积函数定义在 `defs.lean` 的 `integrand2_4 a` 中；
- 当 $a<0$ 时，在 $[a,0]$ 上仍有 $a^2-x^2\ge0$（根号定义域无问题），仅因定向积分
  区间反转而导致结果变号为 $-\dfrac{\pi a^4}{16}$；题面按通常约定默认 $a>0$，故命题
  显式限定 `0 < a`；
- 命题断言区间积分等式
  `∫ x in (0:ℝ)..a, integrand2_4 a x = a^4 * Real.pi / 16`。
-/

/-- 第 2-4 题：对 $a>0$，
$\displaystyle\int_0^a x^2\sqrt{a^2-x^2}\,dx=\frac{\pi a^4}{16}$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ a : ℝ, 0 < a →
    (∫ x in (0 : ℝ)..a, integrand2_4 a x) = a ^ 4 * Real.pi / 16

end

end awesome_exams.ma117.final.y2023_fall.p2_4
