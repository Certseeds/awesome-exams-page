module

public import awesome_exams.ma117.final.y2021_fall.p1_4.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p1_4

open MeasureTheory

@[expose] public section

/-!
# MA117 2021 秋 期末 第 1-4 题（选择题）

原题面：若 $\int_0^x f(t)\,dt=\dfrac{x^4}{2}$，则
$$\int_0^4 \frac{1}{\sqrt{x}}f(\sqrt{x})\,dx=$$
(A) $8$；(B) $16$；(C) $128$；(D) $256$。

正确选项：(B) $16$。

形式化约定：回忆版题面未显式写出 $f$ 连续，而使用变上限积分求导定理
（$\frac{d}{dx}\int_0^x f(t)\,dt=f(x)$）通常需 $f$ 连续，故这里显式加入
`Continuous f` 假设；若只按 Lebesgue 积分理解恒等式，结论对几乎处处
意义下的 $f$ 仍成立，但证明需用 Lebesgue 微分定理。

命题 `p1_4_stmt` 断言：对任意连续函数 $f:\mathbb R\to\mathbb R$，若
$\int_0^x f(t)\,dt=x^4/2$ 对所有实数 $x$ 成立，则
$\int_0^4 \frac{1}{\sqrt{x}}f(\sqrt{x})\,dx=16$。
-/

/-- 第 1-4 题：由 $\int_0^x f(t)\,dt=x^4/2$ 推出
$\int_0^4 \frac{1}{\sqrt{x}}f(\sqrt{x})\,dx=16$（对应选项 (B)）。 -/
abbrev p1_4_stmt : Prop :=
  ∀ f : ℝ → ℝ, Continuous f →
    (∀ x : ℝ, (∫ t in (0 : ℝ)..x, f t) = x ^ 4 / 2) →
    (∫ x in (0 : ℝ)..4, integrand1_4 f x) = 16

end

end awesome_exams.ma117.final.y2021_fall.p1_4
