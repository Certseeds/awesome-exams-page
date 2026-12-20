module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p1_4

@[expose] public section

/-!
# MA117 2021 秋 期末 第 1-4 题（选择题）的给定对象

原题面：若 $\int_0^x f(t)\,dt=\dfrac{x^4}{2}$，则
$$\int_0^4 \frac{1}{\sqrt{x}}f(\sqrt{x})\,dx=$$
(A) $8$；(B) $16$；(C) $128$；(D) $256$。

答案：(B) $16$。

推理：对恒等式两边关于 $x$ 求导得 $f(x)=2x^3$（需 $f$ 连续以使用变上限
积分求导定理；见 `statement.lean` 中的说明）。作代换 $u=\sqrt{x}$，
$x=u^2$，$dx=2u\,du$，$\dfrac{dx}{\sqrt{x}}=2\,du$，上下限 $0\to0$、$4\to2$：
$$\int_0^4\frac{f(\sqrt{x})}{\sqrt{x}}\,dx
=2\int_0^2 f(u)\,du
=2\cdot\frac{2^4}{2}=16.$$
-/

/-- 第 1-4 题的被积函数 $\dfrac{1}{\sqrt{x}}f(\sqrt{x})$。 -/
noncomputable def integrand1_4 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / Real.sqrt x) * f (Real.sqrt x)

end

end awesome_exams.ma117.final.y2021_fall.p1_4
