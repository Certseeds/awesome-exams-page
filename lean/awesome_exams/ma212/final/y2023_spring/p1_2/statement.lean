module

public import awesome_exams.ma212.final.y2023_spring.p1_2.defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 选择题 1-2

原题面：已知 $X$ 的概率密度函数为
$$f(x)=\begin{cases}
\lambda^2 x e^{-\lambda x}, & x>0,\\
0, & x\le 0,
\end{cases}$$
其中 $\lambda$ 是一常数，则 $E(1/X)=(\quad)$。

选项：
A. $\lambda^2$；B. $\frac{2}{\lambda}$；C. $\lambda$；D. $\frac{\lambda}{2}$。

独立计算：当 $\lambda>0$ 时（否则不能归一化为概率密度），
$$E\!\left(\frac1X\right)
=\int_0^\infty \frac1x\cdot \lambda^2 x e^{-\lambda x}\,\mathrm{d}x
=\lambda^2\int_0^\infty e^{-\lambda x}\,\mathrm{d}x
=\lambda^2\cdot\frac1\lambda=\lambda.$$
同时 $\int_0^\infty \lambda^2 x e^{-\lambda x}\,\mathrm{d}x
=\lambda^2\cdot\frac1{\lambda^2}=1$。故答案为 C。
-/

/-- 1-2 题：当 $\lambda>0$ 时，题给密度归一化为概率测度，且 $E(1/X)=\lambda$（选项 C）。 -/
abbrev p1_2_stmt : Prop :=
  ∀ lam : ℝ, 0 < lam →
    IsProbabilityMeasure (measure12 lam) ∧
      ∫ x : ℝ, x⁻¹ ∂(measure12 lam) = lam

end

end awesome_exams.ma212.final.y2023_spring.p1_2
